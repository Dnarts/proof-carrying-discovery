/-!
G1 — Global singleton encoding, candidate for Lean 4.36.0.
No explicit imports. No classical tactics. This is a new module; it does not
modify G5 or the published SingletonSwitching module.

The decoder receives only the final satisfying restriction and block codes.
The selected terms are kept in the proof trace, not in the transmitted code.
A symbol contains a literal slot and the actual branch bit. A delimiter bit
can serialize the nonempty blocks (the proof below uses the block-list form).

Scope: canonical BLOCK traces, not the existence of a deep CDT branch or the
weighted switching inequality. The latter require separate composition.
-/
namespace GlobalSingletonEncoding

inductive RowState where
  | E
  | U (addr : Nat)
  | S (addr : Nat)
  deriving DecidableEq, Repr

structure Literal where
  row : Nat
  addr : Nat
  positive : Bool
  deriving DecidableEq, Repr

abbrev Term := List Literal
abbrev DNF := List Term
abbrev Assignment := Nat → RowState

/-- Some b = forced literal value; none = dependent on this free row. -/
def litValue (r : RowState) (l : Literal) : Option Bool :=
  match r with
  | .E => some (!l.positive)
  | .U j => some (if j = l.addr then l.positive else !l.positive)
  | .S j => if j = l.addr then none else some (!l.positive)

inductive Refines : RowState → RowState → Prop where
  | same (r : RowState) : Refines r r
  | fix (j : Nat) : Refines (.S j) (.U j)
  | erase (j : Nat) : Refines (.S j) .E

abbrev RefinesAll (r s : Assignment) : Prop := ∀ x, Refines (r x) (s x)

theorem refines_trans {a b c : RowState} (h : Refines a b) (k : Refines b c) :
    Refines a c := by
  cases h with
  | same _ => exact k
  | fix j => cases k; exact .fix j
  | erase j => cases k; exact .erase j

theorem refines_E {r : RowState} (h : Refines .E r) : r = .E := by
  cases h
  rfl

theorem refines_U {j : Nat} {r : RowState} (h : Refines (.U j) r) : r = .U j := by
  cases h
  rfl

theorem lit_stable {r s : RowState} (h : Refines r s) (l : Literal) (b : Bool)
    (hv : litValue r l = some b) : litValue s l = some b := by
  cases h with
  | same _ => exact hv
  | fix j =>
    by_cases hj : j = l.addr
    · simp [litValue, hj] at hv
    · simpa [litValue, hj] using hv
  | erase j =>
    by_cases hj : j = l.addr
    · simp [litValue, hj] at hv
    · simpa [litValue, hj] using hv

theorem unknown_free {r : RowState} (l : Literal) (h : litValue r l = none) :
    r = .S l.addr := by
  cases r with
  | E => simp [litValue] at h
  | U j => simp [litValue] at h
  | S j =>
    by_cases hj : j = l.addr
    · rw [hj]
    · simp [litValue, hj] at h

/-- Syntactic test for a nonzero term under a restriction. For normalized
terms it is the semantic nonzero test; the model below proves the stronger
local fact needed for decoding (all unresolved literals become true). -/
def possible (r : Assignment) : Term → Bool
  | [] => true
  | l :: ls => if litValue (r l.row) l = some false then false else possible r ls

def satisfied (r : Assignment) : Term → Bool
  | [] => true
  | l :: ls => if litValue (r l.row) l = some true then satisfied r ls else false

def firstPossible (r : Assignment) : DNF → Option Term
  | [] => none
  | t :: ts => if possible r t then some t else firstPossible r ts

def firstTrue (r : Assignment) : DNF → Option Term
  | [] => none
  | t :: ts => if satisfied r t then some t else firstTrue r ts

theorem impossible_stable {r s : Assignment} (h : RefinesAll r s) :
    ∀ t : Term, possible r t = false → possible s t = false
  | [], hf => by simp [possible] at hf
  | l :: ls, hf => by
    by_cases hl : litValue (r l.row) l = some false
    · have hs := lit_stable (h l.row) l false hl
      simp [possible, hs]
    · have ht : possible r ls = false := by simpa [possible, hl] using hf
      have hs := impossible_stable h ls ht
      simp [possible, hs]

theorem satisfied_possible (r : Assignment) : ∀ t : Term,
    satisfied r t = true → possible r t = true
  | [], _ => rfl
  | l :: ls, ht => by
    by_cases hl : litValue (r l.row) l = some true
    · have hh : satisfied r ls = true := by simpa [satisfied, hl] using ht
      have hp := satisfied_possible r ls hh
      simp [possible, hl, hp]
    · simp [satisfied, hl] at ht

theorem possible_lit (r : Assignment) : ∀ (t : Term) (l : Literal),
    possible r t = true → l ∈ t → litValue (r l.row) l ≠ some false
  | [], _, _, hm => by simp at hm
  | a :: ts, l, hp, hm => by
    by_cases ha : litValue (r a.row) a = some false
    · simp [possible, ha] at hp
    · have ht : possible r ts = true := by simpa [possible, ha] using hp
      rcases List.mem_cons.mp hm with he | hr
      · subst l
        exact ha
      · exact possible_lit r ts l ht hr

theorem satisfied_of_all (r : Assignment) : ∀ t : Term,
    (∀ l, l ∈ t → litValue (r l.row) l = some true) → satisfied r t = true
  | [], _ => rfl
  | l :: ls, h => by
    have hl := h l (List.Mem.head ls)
    have ht := satisfied_of_all r ls (fun a ha => h a (List.mem_cons_of_mem l ha))
    simp [satisfied, hl, ht]

theorem first_possible_sound (r : Assignment) : ∀ (F : DNF) (t : Term),
    firstPossible r F = some t → t ∈ F ∧ possible r t = true
  | [], _, h => by simp [firstPossible] at h
  | a :: ts, t, h => by
    cases ha : possible r a with
    | false =>
      have ht : firstPossible r ts = some t := by simpa [firstPossible, ha] using h
      obtain ⟨hm, hp⟩ := first_possible_sound r ts t ht
      exact ⟨List.mem_cons_of_mem a hm, hp⟩
    | true =>
      have he : a = t := by simpa [firstPossible, ha] using h
      subst t
      exact ⟨List.Mem.head ts, ha⟩

/-- The first possible term in the old restriction is the first true term
in any refinement satisfying that particular term. Earlier false terms
cannot become true. No term index is needed in the transmitted code. -/
theorem first_true_transport {r s : Assignment} (h : RefinesAll r s) :
    ∀ (F : DNF) (t : Term), firstPossible r F = some t →
      satisfied s t = true → firstTrue s F = some t
  | [], _, hf, _ => by simp [firstPossible] at hf
  | a :: ts, t, hf, ht => by
    cases ha : possible r a with
    | false =>
      have hf' : firstPossible r ts = some t := by simpa [firstPossible, ha] using hf
      have hfalse := impossible_stable h a ha
      have hnot : satisfied s a = false := by
        cases hs : satisfied s a with
        | false => rfl
        | true =>
          have hp := satisfied_possible s a hs
          simp [hfalse] at hp
      have hrec := first_true_transport h ts t hf' ht
      simp [firstTrue, hnot, hrec]
    | true =>
      have he : a = t := by simpa [firstPossible, ha] using hf
      subst t
      simp [firstTrue, ht]

/-! ### A literal slot identifies both a row and its original marker. -/
structure Symbol where
  slot : Nat
  emptyBranch : Bool
  deriving DecidableEq, Repr

structure Edit where
  lit : Literal
  emptyBranch : Bool
  deriving DecidableEq, Repr

abbrev BlockCode := List Symbol

def nthLit : Term → Nat → Option Literal
  | [], _ => none
  | l :: _, 0 => some l
  | _ :: ls, n + 1 => nthLit ls n

def liftCode : BlockCode → BlockCode
  | [] => []
  | s :: ss => ⟨s.slot + 1, s.emptyBranch⟩ :: liftCode ss

def expand (t : Term) : BlockCode → List Edit
  | [] => []
  | s :: ss =>
    match nthLit t s.slot with
    | none => expand t ss
    | some l => ⟨l, s.emptyBranch⟩ :: expand t ss

def codeFor (r : Assignment) (branch : Nat → Bool) : Term → BlockCode
  | [] => []
  | l :: ls =>
    if litValue (r l.row) l = none then
      ⟨0, branch l.row⟩ :: liftCode (codeFor r branch ls)
    else liftCode (codeFor r branch ls)

def dependentEdits (r : Assignment) (branch : Nat → Bool) : Term → List Edit
  | [] => []
  | l :: ls =>
    if litValue (r l.row) l = none then ⟨l, branch l.row⟩ :: dependentEdits r branch ls
    else dependentEdits r branch ls

theorem expand_lift (l : Literal) (t : Term) : ∀ c : BlockCode,
    expand (l :: t) (liftCode c) = expand t c
  | [] => rfl
  | s :: ss => by
    simp only [liftCode, expand, nthLit]
    rw [expand_lift l t ss]

theorem expand_codeFor (r : Assignment) (branch : Nat → Bool) : ∀ t : Term,
    expand t (codeFor r branch t) = dependentEdits r branch t
  | [] => rfl
  | l :: ls => by
    by_cases hl : litValue (r l.row) l = none
    · simp only [codeFor, hl, ite_true, expand, nthLit, dependentEdits]
      rw [expand_lift, expand_codeFor r branch ls]
    · simp only [codeFor, hl, ite_false, dependentEdits]
      rw [expand_lift, expand_codeFor r branch ls]

theorem lift_length : ∀ c : BlockCode, (liftCode c).length = c.length
  | [] => rfl
  | _ :: ss => by simp [liftCode, lift_length ss]

theorem code_length_le (r : Assignment) (branch : Nat → Bool) : ∀ t : Term,
    (codeFor r branch t).length ≤ t.length
  | [] => by simp [codeFor]
  | l :: ls => by
    have h := code_length_le r branch ls
    by_cases hl : litValue (r l.row) l = none
    · simp [codeFor, hl, lift_length]
      omega
    · simp [codeFor, hl, lift_length]
      omega

theorem lift_slots (c : BlockCode) (w : Nat)
    (h : ∀ s, s ∈ c → s.slot < w) : ∀ s, s ∈ liftCode c → s.slot < w + 1 := by
  induction c with
  | nil => intro s hs; simp [liftCode] at hs
  | cons a cs ih =>
    intro s hs
    change s ∈ (⟨a.slot + 1, a.emptyBranch⟩ : Symbol) :: liftCode cs at hs
    rcases List.mem_cons.mp hs with he | ht
    · subst s
      have ha := h a (List.Mem.head cs)
      change a.slot + 1 < w + 1
      omega
    · exact ih (fun b hb => h b (List.mem_cons_of_mem a hb)) s ht

theorem code_slots (r : Assignment) (branch : Nat → Bool) : ∀ t : Term,
    ∀ s, s ∈ codeFor r branch t → s.slot < t.length
  | [], s, h => by simp [codeFor] at h
  | l :: ls, s, h => by
    have ht := lift_slots (codeFor r branch ls) ls.length (code_slots r branch ls)
    by_cases hl : litValue (r l.row) l = none
    · have hs : s ∈ (⟨0, branch l.row⟩ : Symbol) :: liftCode (codeFor r branch ls) := by
        simpa [codeFor, hl] using h
      rcases List.mem_cons.mp hs with he | hr
      · subst s
        simp
      · exact ht s hr
    · have hs : s ∈ liftCode (codeFor r branch ls) := by simpa [codeFor, hl] using h
      exact ht s hs

/-! ### Row patches and local well-formedness, derived from the generator. -/
def findEdit : List Edit → Nat → Option Edit
  | [], _ => none
  | e :: es, x => if e.lit.row = x then some e else findEdit es x

def satState (e : Edit) : RowState := if e.lit.positive then .U e.lit.addr else .E

def actualState (e : Edit) : RowState := if e.emptyBranch then .E else .U e.lit.addr

def restoreState (e : Edit) : RowState := .S e.lit.addr

def patch (f : Edit → RowState) (r : Assignment) (es : List Edit) : Assignment :=
  fun x => match findEdit es x with
  | none => r x
  | some e => f e

theorem findEdit_sound (r : Assignment) (branch : Nat → Bool) :
    ∀ (t : Term) (x : Nat) (e : Edit), findEdit (dependentEdits r branch t) x = some e →
      e.lit ∈ t ∧ e.lit.row = x ∧ litValue (r x) e.lit = none
  | [], _, _, h => by simp [dependentEdits, findEdit] at h
  | l :: ls, x, e, h => by
    by_cases hl : litValue (r l.row) l = none
    · by_cases hx : l.row = x
      · have he : (⟨l, branch l.row⟩ : Edit) = e := by
          simp only [dependentEdits, hl, findEdit, ← hx, ite_true,
            Option.some.injEq] at h
          exact h
        subst e
        refine ⟨List.Mem.head ls, hx, ?_⟩
        simpa [hx] using hl
      · have hh : findEdit (dependentEdits r branch ls) x = some e := by
          simpa [dependentEdits, hl, findEdit, hx] using h
        obtain ⟨hm, hr, hu⟩ := findEdit_sound r branch ls x e hh
        exact ⟨List.mem_cons_of_mem l hm, hr, hu⟩
    · have hh : findEdit (dependentEdits r branch ls) x = some e := by
        simpa [dependentEdits, hl] using h
      obtain ⟨hm, hr, hu⟩ := findEdit_sound r branch ls x e hh
      exact ⟨List.mem_cons_of_mem l hm, hr, hu⟩

theorem findEdit_exists (r : Assignment) (branch : Nat → Bool) :
    ∀ (t : Term) (l : Literal), l ∈ t → litValue (r l.row) l = none →
      ∃ e, findEdit (dependentEdits r branch t) l.row = some e
  | [], _, hm, _ => by simp at hm
  | a :: ls, l, hm, hu => by
    by_cases ha : litValue (r a.row) a = none
    · by_cases hr : a.row = l.row
      · refine ⟨⟨a, branch a.row⟩, ?_⟩
        have ha' : litValue (r l.row) a = none := by rw [← hr]; exact ha
        simp only [dependentEdits, ha', findEdit, hr, ite_true]
      · have htail : l ∈ ls := by
          rcases List.mem_cons.mp hm with he | ht
          · subst l; exact False.elim (hr rfl)
          · exact ht
        obtain ⟨e, he⟩ := findEdit_exists r branch ls l htail hu
        exact ⟨e, by simpa [dependentEdits, ha, findEdit, hr] using he⟩
    · have htail : l ∈ ls := by
        rcases List.mem_cons.mp hm with he | ht
        · subst l; exact False.elim (ha hu)
        · exact ht
      obtain ⟨e, he⟩ := findEdit_exists r branch ls l htail hu
      exact ⟨e, by simpa [dependentEdits, ha] using he⟩

/-- Excludes opposite signs at the same address. The normalized terms in the
paper satisfy this, and have no repeated literals. Distinct dependent
literals at one row must have the same address and sign. -/
def NoOpposite (t : Term) : Prop :=
  ∀ l k : Literal, l ∈ t → k ∈ t → l.row = k.row → l.addr = k.addr →
    l.positive = k.positive

theorem sat_matches (e : Edit) (l : Literal) (ha : e.lit.addr = l.addr)
    (hp : e.lit.positive = l.positive) : litValue (satState e) l = some true := by
  cases hb : l.positive with
  | false =>
    have he : e.lit.positive = false := hp.trans hb
    simp [satState, he, litValue, hb]
  | true =>
    have he : e.lit.positive = true := hp.trans hb
    simp [satState, he, litValue, hb, ha]

structure Block where
  term : Term
  code : BlockCode
  deriving DecidableEq, Repr

def blockEdits (b : Block) : List Edit := expand b.term b.code

structure LegalBlock (F : DNF) (r : Assignment) (b : Block) : Prop where
  selected : firstPossible r F = some b.term
  fresh : ∀ x e, findEdit (blockEdits b) x = some e → r x = .S e.lit.addr
  covered : ∀ l, l ∈ b.term → litValue (r l.row) l = none →
    ∃ e, findEdit (blockEdits b) l.row = some e ∧ litValue (satState e) l = some true

def makeBlock (r : Assignment) (branch : Nat → Bool) (t : Term) : Block :=
  ⟨t, codeFor r branch t⟩

theorem makeBlock_legal (F : DNF) (r : Assignment) (branch : Nat → Bool) (t : Term)
    (hsel : firstPossible r F = some t) (hn : NoOpposite t) :
    LegalBlock F r (makeBlock r branch t) := by
  have heq : blockEdits (makeBlock r branch t) = dependentEdits r branch t :=
    expand_codeFor r branch t
  constructor
  · exact hsel
  · intro x e h
    rw [heq] at h
    exact unknown_free e.lit (findEdit_sound r branch t x e h).2.2
  · intro l hm hu
    change l ∈ t at hm
    obtain ⟨e, he⟩ := findEdit_exists r branch t l hm hu
    obtain ⟨hmem, hr, hv⟩ := findEdit_sound r branch t l.row e he
    have haddr : e.lit.addr = l.addr := RowState.S.inj
      ((unknown_free e.lit hv).symm.trans (unknown_free l hu))
    have hsign := hn e.lit l hmem hm hr haddr
    exact ⟨e, by rw [heq]; exact he, sat_matches e l haddr hsign⟩

theorem sat_refines (e : Edit) : Refines (.S e.lit.addr) (satState e) := by
  cases h : e.lit.positive with
  | false => simpa [satState, h] using Refines.erase e.lit.addr
  | true => simpa [satState, h] using Refines.fix e.lit.addr

theorem actual_refines (e : Edit) : Refines (.S e.lit.addr) (actualState e) := by
  cases h : e.emptyBranch with
  | false => simpa [actualState, h] using Refines.fix e.lit.addr
  | true => simpa [actualState, h] using Refines.erase e.lit.addr

theorem actual_stable (e : Edit) {z : RowState} (h : Refines (actualState e) z) :
    z = actualState e := by
  cases hb : e.emptyBranch with
  | false =>
    have hh : Refines (.U e.lit.addr) z := by simpa [actualState, hb] using h
    simpa [actualState, hb] using refines_U hh
  | true =>
    have hh : Refines .E z := by simpa [actualState, hb] using h
    simpa [actualState, hb] using refines_E hh

theorem patch_actual_refines {F : DNF} {r : Assignment} {b : Block}
    (h : LegalBlock F r b) : RefinesAll r (patch actualState r (blockEdits b)) := by
  intro x
  cases he : findEdit (blockEdits b) x with
  | none => simpa [patch, he] using Refines.same (r x)
  | some e =>
    have hf := h.fresh x e he
    simpa [patch, he, hf] using actual_refines e

theorem overwrite_refines {F : DNF} {r z : Assignment} {b : Block}
    (h : LegalBlock F r b) (hz : RefinesAll (patch actualState r (blockEdits b)) z) :
    RefinesAll r (patch satState z (blockEdits b)) := by
  intro x
  cases he : findEdit (blockEdits b) x with
  | none =>
    have hh : Refines (r x) (z x) := by simpa [patch, he] using hz x
    simpa [patch, he] using hh
  | some e =>
    have hf := h.fresh x e he
    simpa [patch, he, hf] using sat_refines e

theorem overwrite_satisfies {F : DNF} {r z : Assignment} {b : Block}
    (h : LegalBlock F r b) (hz : RefinesAll (patch actualState r (blockEdits b)) z) :
    satisfied (patch satState z (blockEdits b)) b.term = true := by
  have hr := overwrite_refines h hz
  have hp := (first_possible_sound r F b.term h.selected).2
  apply satisfied_of_all
  intro l hm
  cases hv : litValue (r l.row) l with
  | none =>
    obtain ⟨e, he, ht⟩ := h.covered l hm hv
    simpa [patch, he] using ht
  | some v =>
    cases v with
    | false => exact False.elim (possible_lit r b.term l hp hm hv)
    | true => exact lit_stable (hr l.row) l true hv

theorem overwrite_then_actual {r z : Assignment} (es : List Edit)
    (h : RefinesAll (patch actualState r es) z) :
    patch actualState (patch satState z es) es = z := by
  funext x
  cases he : findEdit es x with
  | none => simp [patch, he]
  | some e =>
    have hh : Refines (actualState e) (z x) := by simpa [patch, he] using h x
    have hz := actual_stable e hh
    simpa [patch, he] using hz.symm

theorem actual_then_restore {F : DNF} {r : Assignment} {b : Block}
    (h : LegalBlock F r b) :
    patch restoreState (patch actualState r (blockEdits b)) (blockEdits b) = r := by
  funext x
  cases he : findEdit (blockEdits b) x with
  | none => simp [patch, he]
  | some e =>
    have hf := h.fresh x e he
    simpa [patch, he, restoreState] using hf.symm

/-! ### Global round trip. The induction derives, rather than assumes,
the decoder invariant about earlier terms and untouched rows. -/
inductive ValidTrace (F : DNF) : Assignment → List Block → Prop where
  | nil (r : Assignment) : ValidTrace F r []
  | cons (r : Assignment) (b : Block) (bs : List Block) :
      LegalBlock F r b → ValidTrace F (patch actualState r (blockEdits b)) bs →
      ValidTrace F r (b :: bs)

def encodeTrace : Assignment → List Block → Assignment
  | r, [] => r
  | r, b :: bs => patch satState (encodeTrace (patch actualState r (blockEdits b)) bs) (blockEdits b)

def traceCodes : List Block → List BlockCode
  | [] => []
  | b :: bs => b.code :: traceCodes bs

def decodeTrace (F : DNF) : Assignment → List BlockCode → Option Assignment
  | r, [] => some r
  | r, c :: cs =>
    match firstTrue r F with
    | none => none
    | some t =>
      let es := expand t c
      match decodeTrace F (patch actualState r es) cs with
      | none => none
      | some z => some (patch restoreState z es)

theorem encode_refines {F : DNF} {r : Assignment} {bs : List Block}
    (h : ValidTrace F r bs) : RefinesAll r (encodeTrace r bs) := by
  induction h with
  | nil r => exact fun x => Refines.same (r x)
  | cons r b bs hb ht ih =>
    exact overwrite_refines hb ih

theorem decode_step (F : DNF) (r z : Assignment) (t : Term) (c : BlockCode)
    (cs : List BlockCode) (hfirst : firstTrue r F = some t)
    (hrec : decodeTrace F (patch actualState r (expand t c)) cs = some z) :
    decodeTrace F r (c :: cs) = some (patch restoreState z (expand t c)) := by
  simp only [decodeTrace, hfirst, hrec]

theorem global_roundtrip {F : DNF} {r : Assignment} {bs : List Block}
    (h : ValidTrace F r bs) : decodeTrace F (encodeTrace r bs) (traceCodes bs) = some r := by
  induction h with
  | nil r => rfl
  | cons r b bs hb ht ih =>
    let es := blockEdits b
    let z := encodeTrace (patch actualState r es) bs
    have hz : RefinesAll (patch actualState r es) z := encode_refines ht
    have hsat : satisfied (patch satState z es) b.term = true := overwrite_satisfies hb hz
    have href : RefinesAll r (patch satState z es) := overwrite_refines hb hz
    have hfirst := first_true_transport href F b.term hb.selected hsat
    have hactual : patch actualState (patch satState z es) es = z := overwrite_then_actual es hz
    have hrec : decodeTrace F z (traceCodes bs) = some (patch actualState r es) := ih
    have hrest : patch restoreState (patch actualState r es) es = r := actual_then_restore hb
    have hrec' : decodeTrace F (patch actualState (patch satState z es) es) (traceCodes bs) =
        some (patch actualState r es) := by rw [hactual, hrec]
    have hstep : decodeTrace F (patch satState z es) (b.code :: traceCodes bs) =
        some (patch restoreState (patch actualState r es) es) :=
      decode_step F (patch satState z es) (patch actualState r es) b.term b.code
        (traceCodes bs) hfirst hrec'
    change decodeTrace F (patch satState z es) (b.code :: traceCodes bs) = some r
    rw [hstep, hrest]

/-- Global injection holds even if there are several legal traces for a
restriction. The hidden trace terms are not supplied to the decoder. -/
theorem global_injective {F : DNF} {r s : Assignment} {bs cs : List Block}
    (hr : ValidTrace F r bs) (hs : ValidTrace F s cs)
    (hη : encodeTrace r bs = encodeTrace s cs) (hc : traceCodes bs = traceCodes cs) : r = s := by
  have h := global_roundtrip hr
  rw [hη, hc, global_roundtrip hs] at h
  exact (Option.some.inj h).symm

/-- A generated trace needs only the canonical first possible term and its
branch bits, plus normalization. The encoder's local coverage and freshness
are theorems, not extra obligations placed on the final decoder. -/
inductive CanonicalTrace (F : DNF) : Assignment → List Block → Prop where
  | nil (r : Assignment) : CanonicalTrace F r []
  | cons (r : Assignment) (t : Term) (branch : Nat → Bool) (bs : List Block) :
      firstPossible r F = some t → NoOpposite t →
      CanonicalTrace F (patch actualState r (blockEdits (makeBlock r branch t))) bs →
      CanonicalTrace F r (makeBlock r branch t :: bs)

theorem canonical_valid {F : DNF} {r : Assignment} {bs : List Block}
    (h : CanonicalTrace F r bs) : ValidTrace F r bs := by
  induction h with
  | nil r => exact .nil r
  | cons r t branch bs hsel hn ht ih =>
    exact .cons r (makeBlock r branch t) bs (makeBlock_legal F r branch t hsel hn) ih

theorem canonical_roundtrip {F : DNF} {r : Assignment} {bs : List Block}
    (h : CanonicalTrace F r bs) :
    decodeTrace F (encodeTrace r bs) (traceCodes bs) = some r :=
  global_roundtrip (canonical_valid h)

theorem canonical_injective {F : DNF} {r s : Assignment} {bs cs : List Block}
    (hr : CanonicalTrace F r bs) (hs : CanonicalTrace F s cs)
    (hη : encodeTrace r bs = encodeTrace s cs) (hc : traceCodes bs = traceCodes cs) : r = s :=
  global_injective (canonical_valid hr) (canonical_valid hs) hη hc


/-! ### Semantic nonzero and a delimiter-bit serialization. -/
def completeRow : RowState → RowState
  | .S j => .U j
  | .U j => .U j
  | .E => .E

def complete (r : Assignment) : Assignment := fun x => completeRow (r x)

def FullyFixed (r : Assignment) : Prop := ∀ x j, r x ≠ .S j

theorem complete_refines (r : Assignment) : RefinesAll r (complete r) := by
  intro x
  cases hx : r x with
  | E => simpa [complete, completeRow, hx] using Refines.same RowState.E
  | U j => simpa [complete, completeRow, hx] using Refines.same (RowState.U j)
  | S j => simpa [complete, completeRow, hx] using Refines.fix j

theorem complete_fixed (r : Assignment) : FullyFixed (complete r) := by
  intro x j
  cases hx : r x <;> simp [complete, completeRow, hx]

theorem satisfied_stable {r z : Assignment} (h : RefinesAll r z) : ∀ t : Term,
    satisfied r t = true → satisfied z t = true
  | [], _ => rfl
  | l :: ls, ht => by
    by_cases hl : litValue (r l.row) l = some true
    · have hh : satisfied r ls = true := by simpa [satisfied, hl] using ht
      have hz := lit_stable (h l.row) l true hl
      have htail := satisfied_stable h ls hh
      simp [satisfied, hz, htail]
    · simp [satisfied, hl] at ht

theorem possible_iff_nonzero (r : Assignment) (t : Term) (hn : NoOpposite t) :
    possible r t = true ↔ ∃ z : Assignment, RefinesAll r z ∧ FullyFixed z ∧ satisfied z t = true := by
  constructor
  · intro hp
    have hsel : firstPossible r [t] = some t := by simp [firstPossible, hp]
    let b := makeBlock r (fun _ => false) t
    have hb : LegalBlock [t] r b := makeBlock_legal [t] r (fun _ => false) t hsel hn
    let a := patch actualState r (blockEdits b)
    let z := patch satState a (blockEdits b)
    have ha : RefinesAll a a := fun x => Refines.same (a x)
    have hz : RefinesAll r z := overwrite_refines hb ha
    have ht : satisfied z t = true := overwrite_satisfies hb ha
    exact ⟨complete z, fun x => refines_trans (hz x) (complete_refines z x),
      complete_fixed z, satisfied_stable (complete_refines z) t ht⟩
  · rintro ⟨z, href, _, ht⟩
    cases hp : possible r t with
    | true => rfl
    | false =>
      have hf := impossible_stable href t hp
      have htrue := satisfied_possible z t ht
      simp [hf] at htrue

structure PackedSymbol where
  symbol : Symbol
  last : Bool
  deriving DecidableEq, Repr

def packBlock : BlockCode → List PackedSymbol
  | [] => []
  | [s] => [⟨s, true⟩]
  | s :: t :: ss => ⟨s, false⟩ :: packBlock (t :: ss)

def takeBlock : List PackedSymbol → Option (BlockCode × List PackedSymbol)
  | [] => none
  | a :: as =>
    if a.last then some ([a.symbol], as) else
      match takeBlock as with
      | none => none
      | some (c, rest) => some (a.symbol :: c, rest)

theorem take_pack (s : Symbol) (ss : BlockCode) (tail : List PackedSymbol) :
    takeBlock (packBlock (s :: ss) ++ tail) = some (s :: ss, tail) := by
  induction ss generalizing s with
  | nil => simp [packBlock, takeBlock]
  | cons t ts ih => simp [packBlock, takeBlock, ih t]

theorem packBlock_length : ∀ c : BlockCode, (packBlock c).length = c.length
  | [] => rfl
  | [_] => rfl
  | s :: t :: ss => by
    change (packBlock (t :: ss)).length + 1 = (t :: ss).length + 1
    rw [packBlock_length (t :: ss)]

def packCodes : List BlockCode → List PackedSymbol
  | [] => []
  | c :: cs => packBlock c ++ packCodes cs

def AllNonempty (cs : List BlockCode) : Prop := ∀ c, c ∈ cs → c ≠ []

def unpackCodes : Nat → List PackedSymbol → Option (List BlockCode)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, a :: as =>
    match takeBlock (a :: as) with
    | none => none
    | some (c, rest) =>
      match unpackCodes n rest with
      | none => none
      | some cs => some (c :: cs)

theorem packed_length_ge_blocks : ∀ cs : List BlockCode,
    AllNonempty cs → cs.length ≤ (packCodes cs).length
  | [], _ => by simp [packCodes]
  | c :: cs, h => by
    have hn := h c (List.Mem.head cs)
    have hr := packed_length_ge_blocks cs (fun d hd => h d (List.mem_cons_of_mem c hd))
    cases c with
    | nil => exact False.elim (hn rfl)
    | cons a as =>
      simp only [packCodes, List.length_append, packBlock_length, List.length_cons]
      omega

theorem unpack_cons (p : PackedSymbol) (ps : List PackedSymbol) (n : Nat)
    (c : BlockCode) (rest : List PackedSymbol) (cs : List BlockCode)
    (hp : takeBlock (p :: ps) = some (c, rest))
    (hr : unpackCodes n rest = some cs) :
    unpackCodes (n + 1) (p :: ps) = some (c :: cs) := by
  simp only [unpackCodes, hp, hr]

theorem unpack_pack : ∀ (cs : List BlockCode) (fuel : Nat),
    AllNonempty cs → cs.length ≤ fuel → unpackCodes fuel (packCodes cs) = some cs
  | [], fuel, _, _ => by cases fuel <;> rfl
  | c :: cs, fuel, hn, hf => by
    have hc := hn c (List.Mem.head cs)
    have ht : AllNonempty cs := fun d hd => hn d (List.mem_cons_of_mem c hd)
    cases c with
    | nil => exact False.elim (hc rfl)
    | cons a as =>
      cases fuel with
      | zero => simp at hf
      | succ n =>
        have hle : cs.length ≤ n := by
          change cs.length + 1 ≤ n + 1 at hf
          omega
        have hrec := unpack_pack cs n ht hle
        have hp := take_pack a as (packCodes cs)
        cases as with
        | nil =>
          change unpackCodes (n + 1) (⟨a, true⟩ :: packCodes cs) = some ([a] :: cs)
          apply unpack_cons (⟨a, true⟩ : PackedSymbol) (packCodes cs) n [a] (packCodes cs) cs
          · exact hp
          · exact hrec
        | cons b bs =>
          change unpackCodes (n + 1) (⟨a, false⟩ :: (packBlock (b :: bs) ++ packCodes cs)) =
            some ((a :: b :: bs) :: cs)
          apply unpack_cons (⟨a, false⟩ : PackedSymbol) (packBlock (b :: bs) ++ packCodes cs) n
            (a :: b :: bs) (packCodes cs) cs
          · exact hp
          · exact hrec

theorem packed_roundtrip (cs : List BlockCode) (h : AllNonempty cs) :
    unpackCodes (packCodes cs).length (packCodes cs) = some cs :=
  unpack_pack cs _ h (packed_length_ge_blocks cs h)

theorem packed_injective {cs ds : List BlockCode} (hc : AllNonempty cs)
    (hd : AllNonempty ds) (he : packCodes cs = packCodes ds) : cs = ds := by
  have h := packed_roundtrip cs hc
  rw [he, packed_roundtrip ds hd] at h
  exact (Option.some.inj h).symm

theorem canonical_packed_injective {F : DNF} {r s : Assignment} {bs cs : List Block}
    (hr : CanonicalTrace F r bs) (hs : CanonicalTrace F s cs)
    (hbr : AllNonempty (traceCodes bs)) (hbs : AllNonempty (traceCodes cs))
    (hη : encodeTrace r bs = encodeTrace s cs)
    (hc : packCodes (traceCodes bs) = packCodes (traceCodes cs)) : r = s :=
  canonical_injective hr hs hη (packed_injective hbr hbs hc)


/-! ### Compact alphabet and nonempty canonical query blocks. -/
def bitNat (b : Bool) : Nat := if b then 1 else 0

def symbolNumber (p : PackedSymbol) : Nat :=
  4 * p.symbol.slot + 2 * bitNat p.symbol.emptyBranch + bitNat p.last

theorem bitNat_bound (b : Bool) : bitNat b ≤ 1 := by cases b <;> simp [bitNat]

theorem symbolNumber_bound (p : PackedSymbol) (w : Nat) (h : p.symbol.slot < w) :
    symbolNumber p < 4 * w := by
  have ha := bitNat_bound p.symbol.emptyBranch
  have hb := bitNat_bound p.last
  unfold symbolNumber
  omega

theorem symbolNumber_injective (p q : PackedSymbol) (h : symbolNumber p = symbolNumber q) :
    p = q := by
  cases p with
  | mk ps pl =>
    cases q with
    | mk qs ql =>
      cases ps with
      | mk pi pb =>
        cases qs with
        | mk qi qb =>
          cases pl <;> cases ql <;> cases pb <;> cases qb
          all_goals
            simp only [symbolNumber, bitNat, Bool.false_eq_true,
              reduceIte] at h
            first
              | (exfalso; omega)
              | (have he : pi = qi := by omega
                 simp only [he])

theorem empty_code_satisfied (r : Assignment) (branch : Nat → Bool) : ∀ t : Term,
    possible r t = true → codeFor r branch t = [] → satisfied r t = true
  | [], _, _ => rfl
  | l :: ls, hp, hc => by
    cases hv : litValue (r l.row) l with
    | none => simp [codeFor, hv] at hc
    | some b =>
      cases b with
      | false => simp [possible, hv] at hp
      | true =>
        have ht : possible r ls = true := by simpa [possible, hv] using hp
        have hlen : (liftCode (codeFor r branch ls)).length = 0 := by
          have hh : liftCode (codeFor r branch ls) = [] := by simpa [codeFor, hv] using hc
          rw [hh]; rfl
        rw [lift_length] at hlen
        have htail : codeFor r branch ls = [] := by
          cases hh : codeFor r branch ls with
          | nil => rfl
          | cons a as => simp [hh] at hlen
        have hs := empty_code_satisfied r branch ls ht htail
        simp [satisfied, hv, hs]

theorem query_block_nonempty (r : Assignment) (branch : Nat → Bool) (t : Term)
    (hp : possible r t = true) (hn : satisfied r t = false) : codeFor r branch t ≠ [] := by
  intro h
  have ht := empty_code_satisfied r branch t hp h
  simp [hn] at ht

/-- Unlike CanonicalTrace, QueryTrace stops before a terminal true term. -/
inductive QueryTrace (F : DNF) : Assignment → List Block → Prop where
  | nil (r : Assignment) : QueryTrace F r []
  | cons (r : Assignment) (t : Term) (branch : Nat → Bool) (bs : List Block) :
      firstPossible r F = some t → NoOpposite t → satisfied r t = false →
      QueryTrace F (patch actualState r (blockEdits (makeBlock r branch t))) bs →
      QueryTrace F r (makeBlock r branch t :: bs)

theorem query_canonical {F : DNF} {r : Assignment} {bs : List Block}
    (h : QueryTrace F r bs) : CanonicalTrace F r bs := by
  induction h with
  | nil r => exact .nil r
  | cons r t branch bs hsel hn _ ht ih => exact .cons r t branch bs hsel hn ih

theorem query_codes_nonempty {F : DNF} {r : Assignment} {bs : List Block}
    (h : QueryTrace F r bs) : AllNonempty (traceCodes bs) := by
  induction h with
  | nil r => intro c hc; simp [traceCodes] at hc
  | cons r t branch bs hsel hn hfalse ht ih =>
    intro c hc
    change c ∈ codeFor r branch t :: traceCodes bs at hc
    rcases List.mem_cons.mp hc with he | hr
    · subst c
      exact query_block_nonempty r branch t (first_possible_sound r F t hsel).2 hfalse
    · exact ih c hr

theorem query_packed_injective {F : DNF} {r s : Assignment} {bs cs : List Block}
    (hr : QueryTrace F r bs) (hs : QueryTrace F s cs)
    (hη : encodeTrace r bs = encodeTrace s cs)
    (hc : packCodes (traceCodes bs) = packCodes (traceCodes cs)) : r = s :=
  canonical_packed_injective (query_canonical hr) (query_canonical hs)
    (query_codes_nonempty hr) (query_codes_nonempty hs) hη hc

#print axioms refines_trans
#print axioms refines_E
#print axioms refines_U
#print axioms lit_stable
#print axioms unknown_free
#print axioms impossible_stable
#print axioms satisfied_possible
#print axioms possible_lit
#print axioms satisfied_of_all
#print axioms first_possible_sound
#print axioms first_true_transport
#print axioms expand_lift
#print axioms expand_codeFor
#print axioms lift_length
#print axioms code_length_le
#print axioms lift_slots
#print axioms code_slots
#print axioms findEdit_sound
#print axioms findEdit_exists
#print axioms sat_matches
#print axioms makeBlock_legal
#print axioms sat_refines
#print axioms actual_refines
#print axioms actual_stable
#print axioms patch_actual_refines
#print axioms overwrite_refines
#print axioms overwrite_satisfies
#print axioms overwrite_then_actual
#print axioms actual_then_restore
#print axioms encode_refines
#print axioms decode_step
#print axioms global_roundtrip
#print axioms global_injective
#print axioms canonical_valid
#print axioms canonical_roundtrip
#print axioms canonical_injective

#print axioms complete_refines
#print axioms complete_fixed
#print axioms satisfied_stable
#print axioms possible_iff_nonzero
#print axioms take_pack
#print axioms packBlock_length
#print axioms packed_length_ge_blocks
#print axioms unpack_cons
#print axioms unpack_pack
#print axioms packed_roundtrip
#print axioms packed_injective
#print axioms canonical_packed_injective

#print axioms bitNat_bound
#print axioms symbolNumber_bound
#print axioms symbolNumber_injective
#print axioms empty_code_satisfied
#print axioms query_block_nonempty
#print axioms query_canonical
#print axioms query_codes_nonempty
#print axioms query_packed_injective

end GlobalSingletonEncoding

/-! G1c — finite canonical decision tree and deep-block-prefix extraction.
This extension uses the verified G1 prefix verbatim. The weight transport and
weighted counting bound are separate obligations. -/
namespace GlobalSingletonEncoding

abbrev BranchAssignment := Nat → Bool

def unknownRows (r : Assignment) : Term → List Nat
  | [] => []
  | l :: ls => if litValue (r l.row) l = none then l.row :: unknownRows r ls
      else unknownRows r ls

def termUnknown (r : Assignment) (t : Term) : Nat := (unknownRows r t).length

def totalUnknown (r : Assignment) : DNF → Nat
  | [] => 0
  | t :: ts => termUnknown r t + totalUnknown r ts

def Normalized (F : DNF) : Prop := ∀ t, t ∈ F → NoOpposite t ∧ t.Nodup

theorem unknown_length_code (r : Assignment) (b : BranchAssignment) : ∀ t : Term,
    (unknownRows r t).length = (codeFor r b t).length
  | [] => rfl
  | l :: ls => by
    have h := unknown_length_code r b ls
    by_cases hl : litValue (r l.row) l = none
    · simp only [unknownRows, codeFor, hl, ite_true, List.length_cons, lift_length, h]
    · simp only [unknownRows, codeFor, hl, ite_false, lift_length, h]

theorem unknown_row_mem (r : Assignment) : ∀ (t : Term) (x : Nat),
    x ∈ unknownRows r t ↔ ∃ l, l ∈ t ∧ l.row = x ∧ litValue (r l.row) l = none
  | [], x => by simp [unknownRows]
  | l :: ls, x => by
    have ih := unknown_row_mem r ls x
    by_cases hl : litValue (r l.row) l = none
    · constructor
      · intro hx
        have hm : x ∈ l.row :: unknownRows r ls := by simpa only [unknownRows, hl, ite_true] using hx
        rcases List.mem_cons.mp hm with he | ht
        · exact ⟨l, List.Mem.head ls, he.symm, hl⟩
        · obtain ⟨a, ha, hr, hu⟩ := ih.mp ht
          exact ⟨a, List.mem_cons_of_mem l ha, hr, hu⟩
      · rintro ⟨a, ha, hr, hu⟩
        simp only [unknownRows, hl, ite_true]
        rcases List.mem_cons.mp ha with he | ht
        · subst a
          exact List.mem_cons.mpr (Or.inl hr.symm)
        · exact List.mem_cons_of_mem l.row (ih.mpr ⟨a, ht, hr, hu⟩)
    · constructor
      · intro hx
        have hm : x ∈ unknownRows r ls := by simpa only [unknownRows, hl, ite_false] using hx
        obtain ⟨a, ha, hr, hu⟩ := ih.mp hm
        exact ⟨a, List.mem_cons_of_mem l ha, hr, hu⟩
      · rintro ⟨a, ha, hr, hu⟩
        simp only [unknownRows, hl, ite_false]
        rcases List.mem_cons.mp ha with he | ht
        · subst a
          exact False.elim (hl hu)
        · exact ih.mpr ⟨a, ht, hr, hu⟩

theorem unknown_rows_nodup (r : Assignment) : ∀ t : Term,
    NoOpposite t → t.Nodup → (unknownRows r t).Nodup
  | [], _, _ => by simp [unknownRows]
  | l :: ls, ho, hd => by
    have hparts := List.nodup_cons.mp hd
    have htail : NoOpposite ls := fun a b ha hb => ho a b
      (List.mem_cons_of_mem l ha) (List.mem_cons_of_mem l hb)
    have ih := unknown_rows_nodup r ls htail hparts.2
    by_cases hl : litValue (r l.row) l = none
    · simp only [unknownRows, hl, ite_true]
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hm
      obtain ⟨a, ha, hr, hu⟩ := (unknown_row_mem r ls l.row).mp hm
      have hu' : litValue (r l.row) a = none := by rw [← hr]; exact hu
      have had : a.addr = l.addr := RowState.S.inj ((unknown_free a hu').symm.trans (unknown_free l hl))
      have hs := ho a l (List.mem_cons_of_mem l ha) (List.Mem.head ls) hr had
      have he : a = l := by
        cases a with
        | mk ar aa ap =>
          cases l with
          | mk lr la lp =>
            change ar = lr at hr
            change aa = la at had
            change ap = lp at hs
            subst ar; subst aa; subst ap; rfl
      exact hparts.1 (he ▸ ha)
    · simpa only [unknownRows, hl, ite_false] using ih

theorem unknown_source {r z : Assignment} (href : RefinesAll r z) (l : Literal)
    (hz : litValue (z l.row) l = none) : litValue (r l.row) l = none := by
  cases hr : litValue (r l.row) l with
  | none => rfl
  | some v =>
    have h := lit_stable (href l.row) l v hr
    rw [hz] at h
    contradiction

theorem termUnknown_mono {r z : Assignment} (href : RefinesAll r z) : ∀ t : Term,
    termUnknown z t ≤ termUnknown r t
  | [] => Nat.le_refl 0
  | l :: ls => by
    have ih := termUnknown_mono href ls
    by_cases hz : litValue (z l.row) l = none
    · have hr := unknown_source href l hz
      simp only [termUnknown, unknownRows, hz, hr, ite_true, List.length_cons] at *
      omega
    · by_cases hr : litValue (r l.row) l = none
      · simp only [termUnknown, unknownRows, hz, hr, ite_false, ite_true, List.length_cons] at *
        omega
      · simpa only [termUnknown, unknownRows, hz, hr, ite_false] using ih

theorem totalUnknown_mono {r z : Assignment} (href : RefinesAll r z) : ∀ F : DNF,
    totalUnknown z F ≤ totalUnknown r F
  | [] => Nat.le_refl 0
  | t :: ts => Nat.add_le_add (termUnknown_mono href t) (totalUnknown_mono href ts)

theorem totalUnknown_strict {r z : Assignment} (href : RefinesAll r z) (t : Term)
    (ht : termUnknown z t < termUnknown r t) : ∀ F : DNF,
    t ∈ F → totalUnknown z F < totalUnknown r F
  | [], hm => by simp at hm
  | a :: as, hm => by
    rcases List.mem_cons.mp hm with he | hm'
    · subst a
      have h := totalUnknown_mono href as
      simp only [totalUnknown]
      omega
    · have h := termUnknown_mono href a
      have hh := totalUnknown_strict href t ht as hm'
      simp only [totalUnknown]
      omega

def nextRestriction (r : Assignment) (b : BranchAssignment) (t : Term) : Assignment :=
  patch actualState r (blockEdits (makeBlock r b t))

theorem next_refines {F : DNF} {r : Assignment} {t : Term} (b : BranchAssignment)
    (hs : firstPossible r F = some t) (hn : NoOpposite t) :
    RefinesAll r (nextRestriction r b t) :=
  patch_actual_refines (makeBlock_legal F r b t hs hn)

theorem actual_not_free (e : Edit) (j : Nat) : actualState e ≠ .S j := by
  cases hb : e.emptyBranch <;> simp [actualState, hb]

theorem selected_resolved {F : DNF} {r : Assignment} {t : Term} (b : BranchAssignment)
    (hs : firstPossible r F = some t) (hn : NoOpposite t) :
    unknownRows (nextRestriction r b t) t = [] := by
  have legal := makeBlock_legal F r b t hs hn
  cases he : unknownRows (nextRestriction r b t) t with
  | nil => rfl
  | cons x xs =>
    have hm : x ∈ unknownRows (nextRestriction r b t) t := by rw [he]; exact List.Mem.head xs
    obtain ⟨l, hl, hr, hu⟩ := (unknown_row_mem (nextRestriction r b t) t x).mp hm
    have hu0 := unknown_source (next_refines b hs hn) l hu
    obtain ⟨e, hf, _⟩ := legal.covered l hl hu0
    have hz : nextRestriction r b t l.row = actualState e := by
      simp only [nextRestriction, patch, hf]
    exact False.elim (actual_not_free e l.addr (hz.symm.trans (unknown_free l hu)))

theorem selected_unknown_positive {F : DNF} {r : Assignment} {t : Term}
    (hs : firstPossible r F = some t) (hf : satisfied r t = false) :
    0 < termUnknown r t := by
  let b : BranchAssignment := fun _ => false
  have hn := query_block_nonempty r b t (first_possible_sound r F t hs).2 hf
  have hlen := unknown_length_code r b t
  cases hc : codeFor r b t with
  | nil => exact False.elim (hn hc)
  | cons a as =>
    have hp : 0 < (codeFor r b t).length := by simp [hc]
    change 0 < (unknownRows r t).length
    rw [hlen]
    exact hp

theorem next_strict {F : DNF} {r : Assignment} {t : Term} (b : BranchAssignment)
    (hs : firstPossible r F = some t) (hn : NoOpposite t) (hf : satisfied r t = false) :
    totalUnknown (nextRestriction r b t) F < totalUnknown r F := by
  have hz := selected_resolved b hs hn
  have hp := selected_unknown_positive hs hf
  apply totalUnknown_strict (next_refines b hs hn) t _ F (first_possible_sound r F t hs).1
  simpa only [termUnknown, hz, List.length_nil] using hp

theorem termUnknown_le_total (r : Assignment) (t : Term) : ∀ F : DNF,
    t ∈ F → termUnknown r t ≤ totalUnknown r F
  | [], hm => by simp at hm
  | a :: as, hm => by
    rcases List.mem_cons.mp hm with he | ht
    · subst a
      simp only [totalUnknown]
      omega
    · have h := termUnknown_le_total r t as ht
      simp only [totalUnknown]
      omega

/-! A real binary query tree. The explicit exhausted leaf cannot be treated
as rejection or acceptance. Completeness is proved from the fuel measure. -/
inductive CDT where
  | leaf (value : Bool)
  | exhausted
  | query (row : Nat) (lo hi : CDT)

def cdtDepth : CDT → Nat
  | .leaf _ => 0
  | .exhausted => 0
  | .query _ lo hi => 1 + max (cdtDepth lo) (cdtDepth hi)

def CDTComplete : CDT → Prop
  | .leaf _ => True
  | .exhausted => False
  | .query _ lo hi => CDTComplete lo ∧ CDTComplete hi

def setBranch (b : BranchAssignment) (x : Nat) (v : Bool) : BranchAssignment :=
  fun y => if y = x then v else b y

def askRows : List Nat → (BranchAssignment → CDT) → BranchAssignment → CDT
  | [], k, b => k b
  | x :: xs, k, b => .query x (askRows xs k (setBranch b x false))
      (askRows xs k (setBranch b x true))

def buildCDT : Nat → DNF → Assignment → CDT
  | 0, F, r => match firstPossible r F with
    | none => .leaf false
    | some t => if satisfied r t then .leaf true else .exhausted
  | n + 1, F, r => match firstPossible r F with
    | none => .leaf false
    | some t => if satisfied r t then .leaf true else
      askRows (unknownRows r t) (fun b => buildCDT n F (nextRestriction r b t)) (fun _ => false)

def canonicalCDT (F : DNF) (r : Assignment) : CDT := buildCDT (totalUnknown r F) F r

theorem askRows_complete (k : BranchAssignment → CDT) (hk : ∀ b, CDTComplete (k b)) :
    ∀ (xs : List Nat) (b : BranchAssignment), CDTComplete (askRows xs k b)
  | [], b => hk b
  | x :: xs, b => ⟨askRows_complete k hk xs (setBranch b x false),
      askRows_complete k hk xs (setBranch b x true)⟩

theorem build_complete (F : DNF) (hn : Normalized F) : ∀ (n : Nat) (r : Assignment),
    totalUnknown r F ≤ n → CDTComplete (buildCDT n F r)
  | 0, r, hfuel => by
    cases hs : firstPossible r F with
    | none => simp [buildCDT, hs, CDTComplete]
    | some t =>
      cases hf : satisfied r t with
      | true => simp [buildCDT, hs, hf, CDTComplete]
      | false =>
        have hp := selected_unknown_positive hs hf
        have hle := termUnknown_le_total r t F (first_possible_sound r F t hs).1
        exfalso
        omega
  | n + 1, r, hfuel => by
    cases hs : firstPossible r F with
    | none => simp [buildCDT, hs, CDTComplete]
    | some t =>
      cases hf : satisfied r t with
      | true => simp [buildCDT, hs, hf, CDTComplete]
      | false =>
        have hno := (hn t (first_possible_sound r F t hs).1).1
        have hk : ∀ b, CDTComplete (buildCDT n F (nextRestriction r b t)) := by
          intro b
          have hlt := next_strict b hs hno hf
          exact build_complete F hn n (nextRestriction r b t) (by omega)
        simpa only [buildCDT, hs, hf, Bool.false_eq_true, reduceIte] using
          askRows_complete (fun b => buildCDT n F (nextRestriction r b t)) hk (unknownRows r t) (fun _ => false)

theorem canonical_complete (F : DNF) (r : Assignment) (hn : Normalized F) :
    CDTComplete (canonicalCDT F r) := build_complete F hn _ r (Nat.le_refl _)

/-! Maximum depth of a block has an actual branch-assignment witness. -/
theorem askRows_depth_witness (k : BranchAssignment → CDT) : ∀ (xs : List Nat) (b : BranchAssignment),
    ∃ c, cdtDepth (askRows xs k b) = xs.length + cdtDepth (k c)
  | [], b => ⟨b, by simp [askRows]⟩
  | x :: xs, b => by
    let lo := askRows xs k (setBranch b x false)
    let hi := askRows xs k (setBranch b x true)
    obtain ⟨bl, hl⟩ := askRows_depth_witness k xs (setBranch b x false)
    obtain ⟨bh, hh⟩ := askRows_depth_witness k xs (setBranch b x true)
    change cdtDepth lo = xs.length + cdtDepth (k bl) at hl
    change cdtDepth hi = xs.length + cdtDepth (k bh) at hh
    by_cases h : cdtDepth lo ≤ cdtDepth hi
    · refine ⟨bh, ?_⟩
      change 1 + max (cdtDepth lo) (cdtDepth hi) = xs.length + 1 + cdtDepth (k bh)
      rw [Nat.max_eq_right h, hh]
      omega
    · refine ⟨bl, ?_⟩
      have h' : cdtDepth hi ≤ cdtDepth lo := by omega
      change 1 + max (cdtDepth lo) (cdtDepth hi) = xs.length + 1 + cdtDepth (k bl)
      rw [Nat.max_eq_left h', hl]
      omega

def traceCost : List Block → Nat
  | [] => 0
  | b :: bs => b.code.length + traceCost bs

theorem packed_cost : ∀ bs : List Block,
    (packCodes (traceCodes bs)).length = traceCost bs
  | [] => rfl
  | b :: bs => by simp only [traceCodes, packCodes, List.length_append, packBlock_length, traceCost, packed_cost bs]

theorem depth_trace (F : DNF) (hn : Normalized F) : ∀ (n : Nat) (r : Assignment),
    ∃ bs, QueryTrace F r bs ∧ traceCost bs = cdtDepth (buildCDT n F r)
  | 0, r => by
    refine ⟨[], QueryTrace.nil r, ?_⟩
    cases hs : firstPossible r F with
    | none => simp [buildCDT, hs, cdtDepth, traceCost]
    | some t => cases hf : satisfied r t <;> simp [buildCDT, hs, hf, cdtDepth, traceCost]
  | n + 1, r => by
    cases hs : firstPossible r F with
    | none => exact ⟨[], QueryTrace.nil r, by simp [buildCDT, hs, cdtDepth, traceCost]⟩
    | some t =>
      cases hf : satisfied r t with
      | true => exact ⟨[], QueryTrace.nil r, by simp [buildCDT, hs, hf, cdtDepth, traceCost]⟩
      | false =>
        have hno := (hn t (first_possible_sound r F t hs).1).1
        obtain ⟨b, hb⟩ := askRows_depth_witness (fun b => buildCDT n F (nextRestriction r b t))
          (unknownRows r t) (fun _ => false)
        obtain ⟨bs, ht, hd⟩ := depth_trace F hn n (nextRestriction r b t)
        refine ⟨makeBlock r b t :: bs, QueryTrace.cons r t b bs hs hno hf ht, ?_⟩
        change (codeFor r b t).length + traceCost bs = cdtDepth (buildCDT (n + 1) F r)
        rw [← unknown_length_code r b t, hd]
        simpa only [buildCDT, hs, hf, Bool.false_eq_true, reduceIte] using hb.symm

theorem canonical_depth_trace (F : DNF) (r : Assignment) (hn : Normalized F) :
    ∃ bs, QueryTrace F r bs ∧ (packCodes (traceCodes bs)).length = cdtDepth (canonicalCDT F r) := by
  obtain ⟨bs, ht, hd⟩ := depth_trace F hn (totalUnknown r F) r
  exact ⟨bs, ht, (packed_cost bs).trans hd⟩

/-! Stop at the first whole block crossing a positive query threshold. -/
def WidthBound (F : DNF) (w : Nat) : Prop := ∀ t, t ∈ F → t.length ≤ w

def FirstCrossing (bs pre : List Block) (s w : Nat) : Prop :=
  (∃ suf, bs = pre ++ suf) ∧ s ≤ traceCost pre ∧ traceCost pre < s + w ∧
  ∃ before last, pre = before ++ [last] ∧ traceCost before < s

theorem query_trace_cut {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) (w : Nat) (hw : WidthBound F w) :
    ∀ s, 0 < s → s ≤ traceCost bs →
      ∃ pre, QueryTrace F r pre ∧ FirstCrossing bs pre s w := by
  induction ht with
  | nil r =>
    intro s hp hs
    change s ≤ 0 at hs
    exfalso
    omega
  | cons r t b bs hsel hn hf ht ih =>
    intro s hp hs
    let blk := makeBlock r b t
    have hcost : blk.code.length ≤ w := Nat.le_trans (code_length_le r b t)
      (hw t (first_possible_sound r F t hsel).1)
    change s ≤ blk.code.length + traceCost bs at hs
    by_cases hcross : s ≤ blk.code.length
    · refine ⟨[blk], QueryTrace.cons r t b [] hsel hn hf (QueryTrace.nil _), ?_⟩
      refine ⟨⟨bs, rfl⟩, ?_, ?_, ⟨[], blk, rfl, hp⟩⟩
      · simpa only [traceCost, Nat.add_zero] using hcross
      · simp only [traceCost, Nat.add_zero]
        omega
    · have hpos : 0 < s - blk.code.length := by omega
      have hle : s - blk.code.length ≤ traceCost bs := by omega
      obtain ⟨pre, hpre, hprefix, hlow, hupp, hlast⟩ := ih (s - blk.code.length) hpos hle
      obtain ⟨suf, heq⟩ := hprefix
      obtain ⟨before, last, heqlast, hbefore⟩ := hlast
      refine ⟨blk :: pre, QueryTrace.cons r t b pre hsel hn hf hpre, ?_⟩
      refine ⟨⟨suf, ?_⟩, ?_, ?_, ⟨blk :: before, last, ?_, ?_⟩⟩
      · change blk :: bs = blk :: (pre ++ suf)
        rw [heq]
      · simp only [traceCost]; omega
      · simp only [traceCost]; omega
      · change blk :: pre = blk :: (before ++ [last])
        rw [heqlast]
      · simp only [traceCost]; omega

theorem deep_canonical_prefix (F : DNF) (r : Assignment) (w s : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (hp : 0 < s)
    (hd : s ≤ cdtDepth (canonicalCDT F r)) :
    ∃ bs pre, QueryTrace F r bs ∧ QueryTrace F r pre ∧
      FirstCrossing bs pre s w ∧ s ≤ (packCodes (traceCodes pre)).length ∧
      (packCodes (traceCodes pre)).length < s + w := by
  obtain ⟨bs, ht, hlen⟩ := canonical_depth_trace F r hn
  have hcost : s ≤ traceCost bs := by rw [← packed_cost bs, hlen]; exact hd
  obtain ⟨pre, hpre, hc⟩ := query_trace_cut ht w hw s hp hcost
  refine ⟨bs, pre, ht, hpre, hc, ?_, ?_⟩
  · rw [packed_cost]; exact hc.2.1
  · rw [packed_cost]; exact hc.2.2.1


/-! Row accounting: every code symbol names one distinct free row, both
within a normalized block and across the entire generated trace. -/
def blockRows (b : Block) : List Nat := (blockEdits b).map (fun e => e.lit.row)

def traceRows : List Block → List Nat
  | [] => []
  | b :: bs => blockRows b ++ traceRows bs

theorem dependent_rows (r : Assignment) (b : BranchAssignment) : ∀ t : Term,
    (dependentEdits r b t).map (fun e => e.lit.row) = unknownRows r t
  | [] => rfl
  | l :: ls => by
    by_cases h : litValue (r l.row) l = none
    · simp only [dependentEdits, unknownRows, h, ite_true, List.map_cons, dependent_rows r b ls]
    · simp only [dependentEdits, unknownRows, h, ite_false, dependent_rows r b ls]

theorem blockRows_eq (r : Assignment) (b : BranchAssignment) (t : Term) :
    blockRows (makeBlock r b t) = unknownRows r t := by
  change (expand t (codeFor r b t)).map (fun e => e.lit.row) = unknownRows r t
  rw [expand_codeFor, dependent_rows]

theorem block_row_free (r : Assignment) (b : BranchAssignment) (t : Term) (x : Nat)
    (hx : x ∈ blockRows (makeBlock r b t)) : ∃ j, r x = .S j := by
  rw [blockRows_eq] at hx
  obtain ⟨l, _, hr, hv⟩ := (unknown_row_mem r t x).mp hx
  exact ⟨l.addr, by rw [← hr]; exact unknown_free l hv⟩

theorem block_row_fixed (r : Assignment) (b : BranchAssignment) (t : Term) (x : Nat)
    (hx : x ∈ blockRows (makeBlock r b t)) : ∀ j, nextRestriction r b t x ≠ .S j := by
  rw [blockRows_eq] at hx
  obtain ⟨l, hl, hr, hv⟩ := (unknown_row_mem r t x).mp hx
  obtain ⟨e, he⟩ := findEdit_exists r b t l hl hv
  have hfind : findEdit (blockEdits (makeBlock r b t)) x = some e := by
    change findEdit (expand t (codeFor r b t)) x = some e
    rw [expand_codeFor, ← hr]
    exact he
  intro j
  change patch actualState r (blockEdits (makeBlock r b t)) x ≠ .S j
  simp only [patch, hfind]
  exact actual_not_free e j

theorem free_before_refinement {r z : RowState} {j : Nat}
    (h : Refines r z) (hz : z = .S j) : r = .S j := by
  cases h with
  | same _ => exact hz
  | fix _ => contradiction
  | erase _ => contradiction

theorem trace_row_free {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) : ∀ x, x ∈ traceRows bs → ∃ j, r x = .S j := by
  induction ht with
  | nil r => intro x hx; simp [traceRows] at hx
  | cons r t b bs hsel hn hf ht ih =>
    intro x hx
    change x ∈ blockRows (makeBlock r b t) ++ traceRows bs at hx
    rcases List.mem_append.mp hx with hl | hr
    · exact block_row_free r b t x hl
    · obtain ⟨j, hj⟩ := ih x hr
      exact ⟨j, free_before_refinement (next_refines b hsel hn x) hj⟩

theorem nodup_disjoint_append : ∀ (xs ys : List Nat), xs.Nodup → ys.Nodup →
    (∀ x, x ∈ xs → x ∉ ys) → (xs ++ ys).Nodup
  | [], ys, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hd => by
    have hp := List.nodup_cons.mp hx
    have htail := nodup_disjoint_append xs ys hp.2 hy
      (fun a ha => hd a (List.mem_cons_of_mem x ha))
    change (x :: (xs ++ ys)).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_, htail⟩
    intro hm
    rcases List.mem_append.mp hm with hl | hr
    · exact hp.1 hl
    · exact hd x (List.Mem.head xs) hr

theorem trace_rows_distinct {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) (hn : Normalized F) : (traceRows bs).Nodup := by
  induction ht with
  | nil r => simp [traceRows]
  | cons r t b bs hs hno hf ht ih =>
    have hd : (blockRows (makeBlock r b t)).Nodup := by
      rw [blockRows_eq]
      exact unknown_rows_nodup r t hno (hn t (first_possible_sound r F t hs).1).2
    change (blockRows (makeBlock r b t) ++ traceRows bs).Nodup
    apply nodup_disjoint_append _ _ hd ih
    intro x hx hy
    obtain ⟨j, hj⟩ := trace_row_free ht x hy
    exact block_row_fixed r b t x hx j hj

theorem trace_rows_cost {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) : (traceRows bs).length = traceCost bs := by
  induction ht with
  | nil r => rfl
  | cons r t b bs hs hno hf ht ih =>
    change (blockRows (makeBlock r b t) ++ traceRows bs).length = (codeFor r b t).length + traceCost bs
    rw [List.length_append, blockRows_eq, unknown_length_code r b t, ih]

theorem deep_prefix_distinct_rows (F : DNF) (r : Assignment) (w s : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (hp : 0 < s)
    (hd : s ≤ cdtDepth (canonicalCDT F r)) :
    ∃ bs pre, QueryTrace F r bs ∧ QueryTrace F r pre ∧ FirstCrossing bs pre s w ∧
      (traceRows pre).Nodup ∧ (traceRows pre).length = (packCodes (traceCodes pre)).length ∧
      s ≤ (traceRows pre).length ∧ (traceRows pre).length < s + w := by
  obtain ⟨bs, pre, ht, hpre, hc, hlo, hhi⟩ := deep_canonical_prefix F r w s hn hw hp hd
  have he := (trace_rows_cost hpre).trans (packed_cost pre).symm
  exact ⟨bs, pre, ht, hpre, hc, trace_rows_distinct hpre hn, he,
    by rw [he]; exact hlo, by rw [he]; exact hhi⟩

/-! Semantic check: evaluating the built CDT on any fixed completion of
its input restriction agrees with the original DNF. -/
def isEmptyRow : RowState → Bool
  | .E => true
  | _ => false

def evalCDT (z : Assignment) : CDT → Option Bool
  | .leaf v => some v
  | .exhausted => none
  | .query x lo hi => if isEmptyRow (z x) then evalCDT z hi else evalCDT z lo

def collectBranch (z : Assignment) : List Nat → BranchAssignment → BranchAssignment
  | [], b => b
  | x :: xs, b => collectBranch z xs (setBranch b x (isEmptyRow (z x)))

theorem eval_askRows (z : Assignment) (k : BranchAssignment → CDT) : ∀ xs b,
    evalCDT z (askRows xs k b) = evalCDT z (k (collectBranch z xs b))
  | [], b => rfl
  | x :: xs, b => by
    cases hx : isEmptyRow (z x) with
    | false =>
      simpa only [askRows, evalCDT, collectBranch, hx, Bool.false_eq_true, reduceIte] using
        eval_askRows z k xs (setBranch b x false)
    | true =>
      simpa [askRows, evalCDT, collectBranch, hx] using
        eval_askRows z k xs (setBranch b x true)

theorem collect_preserves (z : Assignment) (x : Nat) : ∀ xs b,
    b x = isEmptyRow (z x) → collectBranch z xs b x = isEmptyRow (z x)
  | [], b, h => h
  | y :: ys, b, h => by
    apply collect_preserves z x ys (setBranch b y (isEmptyRow (z y)))
    by_cases hy : x = y
    · subst y; simp [setBranch]
    · simpa only [setBranch, hy, ite_false] using h

theorem collect_agrees (z : Assignment) (x : Nat) : ∀ xs b,
    x ∈ xs → collectBranch z xs b x = isEmptyRow (z x)
  | [], b, hx => by simp at hx
  | y :: ys, b, hx => by
    rcases List.mem_cons.mp hx with he | ht
    · subst y
      exact collect_preserves z x ys (setBranch b x (isEmptyRow (z x))) (by simp [setBranch])
    · exact collect_agrees z x ys (setBranch b y (isEmptyRow (z y))) ht

theorem findEdit_branch (r : Assignment) (b : BranchAssignment) : ∀ t x e,
    findEdit (dependentEdits r b t) x = some e → e.emptyBranch = b x
  | [], x, e, h => by simp [dependentEdits, findEdit] at h
  | l :: ls, x, e, h => by
    by_cases hl : litValue (r l.row) l = none
    · by_cases hx : l.row = x
      · have he : (⟨l, b l.row⟩ : Edit) = e := by
          simp only [dependentEdits, hl, findEdit, ← hx, ite_true, Option.some.injEq] at h
          exact h
        subst e
        change b l.row = b x
        rw [hx]
      · have hh : findEdit (dependentEdits r b ls) x = some e := by
          simpa [dependentEdits, hl, findEdit, hx] using h
        exact findEdit_branch r b ls x e hh
    · have hh : findEdit (dependentEdits r b ls) x = some e := by
        simpa [dependentEdits, hl] using h
      exact findEdit_branch r b ls x e hh

theorem actual_of_completion (e : Edit) {z : RowState} (h : Refines (.S e.lit.addr) z)
    (hf : ∀ j, z ≠ .S j) (hb : e.emptyBranch = isEmptyRow z) : actualState e = z := by
  cases h with
  | same _ => exact False.elim (hf _ rfl)
  | fix j =>
    change e.emptyBranch = false at hb
    simp [actualState, hb]
  | erase j =>
    change e.emptyBranch = true at hb
    simp [actualState, hb]

theorem next_preserves_completion (r z : Assignment) (b : BranchAssignment) (t : Term)
    (href : RefinesAll r z) (hfixed : FullyFixed z)
    (hb : ∀ x, x ∈ unknownRows r t → b x = isEmptyRow (z x)) :
    RefinesAll (nextRestriction r b t) z := by
  intro x
  change Refines (patch actualState r (expand t (codeFor r b t)) x) (z x)
  rw [expand_codeFor]
  cases he : findEdit (dependentEdits r b t) x with
  | none => simpa only [patch, he] using href x
  | some e =>
    obtain ⟨hm, hr, hv⟩ := findEdit_sound r b t x e he
    have hv' : litValue (r e.lit.row) e.lit = none := by rw [hr]; exact hv
    have hx := (unknown_row_mem r t x).mpr ⟨e.lit, hm, hr, hv'⟩
    have hfree := unknown_free e.lit hv
    have hz : Refines (.S e.lit.addr) (z x) := by rw [← hfree]; exact href x
    have hbit := (findEdit_branch r b t x e he).trans (hb x hx)
    have ha := actual_of_completion e hz (hfixed x) hbit
    simp only [patch, he, ha]
    exact Refines.same _

def evalDNF (z : Assignment) : DNF → Bool
  | [] => false
  | t :: ts => satisfied z t || evalDNF z ts

theorem evalDNF_true_of_mem (z : Assignment) (t : Term) (hs : satisfied z t = true) :
    ∀ F : DNF, t ∈ F → evalDNF z F = true
  | [], hm => by simp at hm
  | a :: as, hm => by
    rcases List.mem_cons.mp hm with he | ht
    · subst a; simp [evalDNF, hs]
    · simp [evalDNF, evalDNF_true_of_mem z t hs as ht]

theorem no_possible_false {r z : Assignment} (href : RefinesAll r z) : ∀ F : DNF,
    firstPossible r F = none → evalDNF z F = false
  | [], _ => rfl
  | t :: ts, hs => by
    cases hp : possible r t with
    | true => simp [firstPossible, hp] at hs
    | false =>
      have htail : firstPossible r ts = none := by simpa [firstPossible, hp] using hs
      have hbad := impossible_stable href t hp
      have hf : satisfied z t = false := by
        cases h : satisfied z t with
        | false => rfl
        | true => have htrue := satisfied_possible z t h; rw [hbad] at htrue; contradiction
      simp [evalDNF, hf, no_possible_false href ts htail]

theorem build_semantics (F : DNF) (hn : Normalized F) (z : Assignment) (hfixed : FullyFixed z) :
    ∀ n r, totalUnknown r F ≤ n → RefinesAll r z →
      evalCDT z (buildCDT n F r) = some (evalDNF z F)
  | 0, r, hfuel, href => by
    cases hs : firstPossible r F with
    | none => simp [buildCDT, hs, evalCDT, no_possible_false href F hs]
    | some t =>
      cases hf : satisfied r t with
      | true =>
        have he := evalDNF_true_of_mem z t (satisfied_stable href t hf) F (first_possible_sound r F t hs).1
        simp [buildCDT, hs, hf, evalCDT, he]
      | false =>
        have hp := selected_unknown_positive hs hf
        have hle := termUnknown_le_total r t F (first_possible_sound r F t hs).1
        exfalso
        omega
  | n + 1, r, hfuel, href => by
    cases hs : firstPossible r F with
    | none => simp [buildCDT, hs, evalCDT, no_possible_false href F hs]
    | some t =>
      cases hf : satisfied r t with
      | true =>
        have he := evalDNF_true_of_mem z t (satisfied_stable href t hf) F (first_possible_sound r F t hs).1
        simp [buildCDT, hs, hf, evalCDT, he]
      | false =>
        let b := collectBranch z (unknownRows r t) (fun _ => false)
        have hno := (hn t (first_possible_sound r F t hs).1).1
        have hagree : ∀ x, x ∈ unknownRows r t → b x = isEmptyRow (z x) :=
          fun x hx => collect_agrees z x _ _ hx
        have hnew := next_preserves_completion r z b t href hfixed hagree
        have hlt := next_strict b hs hno hf
        have hrec := build_semantics F hn z hfixed n (nextRestriction r b t) (by omega) hnew
        simp only [buildCDT, hs, hf, Bool.false_eq_true, reduceIte]
        rw [eval_askRows]
        exact hrec

theorem canonical_semantics (F : DNF) (r z : Assignment) (hn : Normalized F)
    (href : RefinesAll r z) (hfixed : FullyFixed z) :
    evalCDT z (canonicalCDT F r) = some (evalDNF z F) :=
  build_semantics F hn z hfixed _ r (Nat.le_refl _) href

#print axioms unknown_length_code
#print axioms unknown_row_mem
#print axioms unknown_rows_nodup
#print axioms unknown_source
#print axioms termUnknown_mono
#print axioms totalUnknown_mono
#print axioms totalUnknown_strict
#print axioms next_refines
#print axioms actual_not_free
#print axioms selected_resolved
#print axioms selected_unknown_positive
#print axioms next_strict
#print axioms termUnknown_le_total
#print axioms askRows_complete
#print axioms build_complete
#print axioms canonical_complete
#print axioms askRows_depth_witness
#print axioms packed_cost
#print axioms depth_trace
#print axioms canonical_depth_trace
#print axioms query_trace_cut
#print axioms deep_canonical_prefix
#print axioms dependent_rows
#print axioms blockRows_eq
#print axioms block_row_free
#print axioms block_row_fixed
#print axioms free_before_refinement
#print axioms trace_row_free
#print axioms nodup_disjoint_append
#print axioms trace_rows_distinct
#print axioms trace_rows_cost
#print axioms deep_prefix_distinct_rows
#print axioms eval_askRows
#print axioms collect_preserves
#print axioms collect_agrees
#print axioms findEdit_branch
#print axioms actual_of_completion
#print axioms next_preserves_completion
#print axioms evalDNF_true_of_mem
#print axioms no_possible_false
#print axioms build_semantics
#print axioms canonical_semantics

end GlobalSingletonEncoding


/-! # G1d — constructive selector, finite key and exact mass transport.
The G1c bytes above are immutable. The candidate below introduces no
new axiom, and uses the same normalized-term and finite-domain semantics.
The final weighted sum over all encoded keys is not part of this extension.
-/
namespace GlobalSingletonEncoding

/-- Deterministic deepest continuation; ties go to the true branch. -/
def chooseBranch (k : BranchAssignment → CDT) : List Nat → BranchAssignment → BranchAssignment
  | [], b => b
  | x :: xs, b =>
    let lo := setBranch b x false
    let hi := setBranch b x true
    if cdtDepth (askRows xs k lo) ≤ cdtDepth (askRows xs k hi) then
      chooseBranch k xs hi
    else chooseBranch k xs lo

theorem chooseBranch_depth (k : BranchAssignment → CDT) :
    ∀ (xs : List Nat) (b : BranchAssignment),
      cdtDepth (askRows xs k b) = xs.length + cdtDepth (k (chooseBranch k xs b))
  | [], b => by simp [askRows, chooseBranch]
  | x :: xs, b => by
    let lo := setBranch b x false
    let hi := setBranch b x true
    have hl := chooseBranch_depth k xs lo
    have hh := chooseBranch_depth k xs hi
    by_cases h : cdtDepth (askRows xs k lo) ≤ cdtDepth (askRows xs k hi)
    · change 1 + max (cdtDepth (askRows xs k lo)) (cdtDepth (askRows xs k hi)) =
        xs.length + 1 + cdtDepth (k (chooseBranch k (x :: xs) b))
      have hc : chooseBranch k (x :: xs) b = chooseBranch k xs hi := by
        change (if cdtDepth (askRows xs k lo) ≤ cdtDepth (askRows xs k hi)
          then chooseBranch k xs hi else chooseBranch k xs lo) = _
        simp only [h, ite_true]
      rw [hc, Nat.max_eq_right h, hh]
      omega
    · change 1 + max (cdtDepth (askRows xs k lo)) (cdtDepth (askRows xs k hi)) =
        xs.length + 1 + cdtDepth (k (chooseBranch k (x :: xs) b))
      have hc : chooseBranch k (x :: xs) b = chooseBranch k xs lo := by
        change (if cdtDepth (askRows xs k lo) ≤ cdtDepth (askRows xs k hi)
          then chooseBranch k xs hi else chooseBranch k xs lo) = _
        simp only [h, ite_false]
      have hle : cdtDepth (askRows xs k hi) ≤ cdtDepth (askRows xs k lo) := by omega
      rw [hc, Nat.max_eq_left hle, hl]
      omega

def chooseTrace : Nat → DNF → Assignment → List Block
  | 0, _, _ => []
  | n + 1, F, r =>
    match firstPossible r F with
    | none => []
    | some t =>
      if satisfied r t then [] else
        let k := fun b => buildCDT n F (nextRestriction r b t)
        let b := chooseBranch k (unknownRows r t) (fun _ => false)
        makeBlock r b t :: chooseTrace n F (nextRestriction r b t)

theorem chooseTrace_spec (F : DNF) (hn : Normalized F) :
    ∀ (n : Nat) (r : Assignment),
      QueryTrace F r (chooseTrace n F r) ∧
      traceCost (chooseTrace n F r) = cdtDepth (buildCDT n F r)
  | 0, r => by
    refine ⟨QueryTrace.nil r, ?_⟩
    cases hs : firstPossible r F with
    | none => simp [chooseTrace, buildCDT, hs, cdtDepth, traceCost]
    | some t => cases hf : satisfied r t <;>
        simp [chooseTrace, buildCDT, hs, hf, cdtDepth, traceCost]
  | n + 1, r => by
    cases hs : firstPossible r F with
    | none =>
      have hc : chooseTrace (n+1) F r = [] := by simp only [chooseTrace, hs]
      rw [hc]
      exact ⟨QueryTrace.nil r, by simp [buildCDT, hs, traceCost, cdtDepth]⟩
    | some t =>
      cases hf : satisfied r t with
      | true =>
        have hc : chooseTrace (n+1) F r = [] := by simp [chooseTrace, hs, hf]
        rw [hc]
        exact ⟨QueryTrace.nil r, by simp [buildCDT, hs, hf, traceCost, cdtDepth]⟩
      | false =>
        let k := fun b => buildCDT n F (nextRestriction r b t)
        let b := chooseBranch k (unknownRows r t) (fun _ => false)
        have hno := (hn t (first_possible_sound r F t hs).1).1
        have hb := chooseBranch_depth k (unknownRows r t) (fun _ => false)
        obtain ⟨ht, hd⟩ := chooseTrace_spec F hn n (nextRestriction r b t)
        simp only [chooseTrace, buildCDT, hs, hf, Bool.false_eq_true, reduceIte]
        change QueryTrace F r (makeBlock r b t :: chooseTrace n F (nextRestriction r b t)) ∧
          traceCost (makeBlock r b t :: chooseTrace n F (nextRestriction r b t)) =
          cdtDepth (askRows (unknownRows r t) k (fun _ => false))
        refine ⟨QueryTrace.cons r t b _ hs hno hf ht, ?_⟩
        change (codeFor r b t).length + traceCost (chooseTrace n F (nextRestriction r b t)) = _
        rw [← unknown_length_code r b t, hd]
        exact hb.symm

/-- Whole-block cut; its theorem requires a positive threshold. -/
def cutTrace : Nat → List Block → List Block
  | _, [] => []
  | s, b :: bs =>
    if s ≤ b.code.length then [b]
    else b :: cutTrace (s - b.code.length) bs

theorem cutTrace_spec {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) (w : Nat) (hw : WidthBound F w) :
    ∀ s, 0 < s → s ≤ traceCost bs →
      QueryTrace F r (cutTrace s bs) ∧ FirstCrossing bs (cutTrace s bs) s w := by
  induction ht with
  | nil r =>
    intro s hp hs
    change s ≤ 0 at hs
    exfalso
    omega
  | cons r t b bs hsel hn hf ht ih =>
    intro s hp hs
    let blk := makeBlock r b t
    have hcost : blk.code.length ≤ w := Nat.le_trans (code_length_le r b t)
      (hw t (first_possible_sound r F t hsel).1)
    change s ≤ blk.code.length + traceCost bs at hs
    by_cases hcross : s ≤ blk.code.length
    · have hc : cutTrace s (blk :: bs) = [blk] := by
        simp only [cutTrace, hcross, ite_true]
      change QueryTrace F r (cutTrace s (blk :: bs)) ∧
        FirstCrossing (blk :: bs) (cutTrace s (blk :: bs)) s w
      rw [hc]
      refine ⟨QueryTrace.cons r t b [] hsel hn hf (QueryTrace.nil _),
        ⟨bs, rfl⟩, ?_, ?_, ⟨[], blk, rfl, hp⟩⟩
      · simpa only [traceCost, Nat.add_zero] using hcross
      · simp only [traceCost, Nat.add_zero]
        omega
    · have hpos : 0 < s - blk.code.length := by omega
      have hle : s - blk.code.length ≤ traceCost bs := by omega
      obtain ⟨hpre, hprefix, hlow, hupp, hlast⟩ := ih (s - blk.code.length) hpos hle
      obtain ⟨suf, heq⟩ := hprefix
      obtain ⟨before, last, heqlast, hbefore⟩ := hlast
      let pre := cutTrace (s - blk.code.length) bs
      have hc : cutTrace s (blk :: bs) = blk :: pre := by
        simp only [cutTrace, hcross, ite_false, pre]
      change QueryTrace F r (cutTrace s (blk :: bs)) ∧
        FirstCrossing (blk :: bs) (cutTrace s (blk :: bs)) s w
      rw [hc]
      refine ⟨QueryTrace.cons r t b pre hsel hn hf hpre, ⟨suf, ?_⟩,
        ?_, ?_, ⟨blk :: before, last, ?_, ?_⟩⟩
      · change blk :: bs = blk :: (pre ++ suf)
        exact congrArg (fun x => blk :: x) heq
      · change s ≤ blk.code.length + traceCost pre
        change s - blk.code.length ≤ traceCost pre at hlow
        omega
      · change blk.code.length + traceCost pre < s + w
        change traceCost pre < s - blk.code.length + w at hupp
        omega
      · change blk :: pre = blk :: (before ++ [last])
        exact congrArg (fun x => blk :: x) heqlast
      · simp only [traceCost]
        omega

def selectedPrefix (F : DNF) (r : Assignment) (s : Nat) : List Block :=
  cutTrace s (chooseTrace (totalUnknown r F) F r)

theorem selectedPrefix_spec (F : DNF) (r : Assignment) (w s : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (hp : 0 < s)
    (hd : s ≤ cdtDepth (canonicalCDT F r)) :
    QueryTrace F r (selectedPrefix F r s) ∧
    s ≤ traceCost (selectedPrefix F r s) ∧ traceCost (selectedPrefix F r s) < s + w := by
  obtain ⟨ht, he⟩ := chooseTrace_spec F hn (totalUnknown r F) r
  have hh : s ≤ traceCost (chooseTrace (totalUnknown r F) F r) := by
    rw [he]
    exact hd
  obtain ⟨hpre, hc⟩ := cutTrace_spec ht w hw s hp hh
  exact ⟨hpre, hc.2.1, hc.2.2.1⟩

/-! ## Finite keys. No equality test on arbitrary infinite functions. -/
def FixedTail (N : Nat) (r : Assignment) : Prop :=
  ∀ x, N ≤ x → r x = .E

/-- Descending row order is part of the format, not an implicit convention. -/
def snapshot : Nat → Assignment → List RowState
  | 0, _ => []
  | n + 1, r => r n :: snapshot n r

theorem snapshot_length : ∀ n r, (snapshot n r).length = n
  | 0, _ => rfl
  | n + 1, r => by simp only [snapshot, List.length_cons, snapshot_length n r]

theorem snapshot_agrees : ∀ n (r z : Assignment),
    snapshot n r = snapshot n z → ∀ x, x < n → r x = z x
  | 0, r, z, _, x, hx => by exfalso; omega
  | n + 1, r, z, h, x, hx => by
    change r n :: snapshot n r = z n :: snapshot n z at h
    have hparts := List.cons.inj h
    by_cases he : x = n
    · subst x
      exact hparts.1
    · exact snapshot_agrees n r z hparts.2 x (by omega)

theorem snapshot_injective (N : Nat) {r z : Assignment}
    (hr : FixedTail N r) (hz : FixedTail N z) (h : snapshot N r = snapshot N z) :
    r = z := by
  funext x
  by_cases hx : x < N
  · exact snapshot_agrees N r z h x hx
  · have hle : N ≤ x := by omega
    exact (hr x hle).trans (hz x hle).symm

theorem encoded_fixedTail {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) (N : Nat) (h : FixedTail N r) :
    FixedTail N (encodeTrace r bs) := by
  intro x hx
  have href := encode_refines (canonical_valid (query_canonical ht)) x
  rw [h x hx] at href
  exact refines_E href

def finiteKey (N : Nat) (r : Assignment) (bs : List Block) :
    List RowState × List PackedSymbol :=
  (snapshot N (encodeTrace r bs), packCodes (traceCodes bs))

theorem finiteKey_injective {F : DNF} {r z : Assignment} {bs cs : List Block}
    (hr : QueryTrace F r bs) (hz : QueryTrace F z cs) (N : Nat)
    (htr : FixedTail N r) (htz : FixedTail N z)
    (h : finiteKey N r bs = finiteKey N z cs) : r = z := by
  have he : snapshot N (encodeTrace r bs) = snapshot N (encodeTrace z cs) :=
    congrArg Prod.fst h
  have hc : packCodes (traceCodes bs) = packCodes (traceCodes cs) :=
    congrArg Prod.snd h
  exact query_packed_injective hr hz
    (snapshot_injective N (encoded_fixedTail hr N htr) (encoded_fixedTail hz N htz) he) hc

theorem selectedKey_injective {F : DNF} {r z : Assignment} (N w s : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (hp : 0 < s)
    (hdr : s ≤ cdtDepth (canonicalCDT F r)) (hdz : s ≤ cdtDepth (canonicalCDT F z))
    (htr : FixedTail N r) (htz : FixedTail N z)
    (h : finiteKey N r (selectedPrefix F r s) = finiteKey N z (selectedPrefix F z s)) :
    r = z :=
  finiteKey_injective (selectedPrefix_spec F r w s hn hw hp hdr).1
    (selectedPrefix_spec F z w s hn hw hp hdz).1 N htr htz h

/-! ## Packed alphabet. The transmitted symbol index is bounded by 4*w. -/
theorem pack_symbol_mem : ∀ (c : BlockCode) (p : PackedSymbol),
    p ∈ packBlock c → p.symbol ∈ c
  | [], p, h => by simp [packBlock] at h
  | [s], p, h => by
    have he : p = (⟨s, true⟩ : PackedSymbol) := by simpa [packBlock] using h
    subst p
    exact List.Mem.head []
  | s :: t :: ss, p, h => by
    change p ∈ (⟨s, false⟩ : PackedSymbol) :: packBlock (t :: ss) at h
    rcases List.mem_cons.mp h with he | ht
    · subst p
      exact List.Mem.head _
    · exact List.mem_cons_of_mem s (pack_symbol_mem (t :: ss) p ht)

theorem packed_alphabet {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) (w : Nat) (hw : WidthBound F w) :
    ∀ p, p ∈ packCodes (traceCodes bs) → symbolNumber p < 4 * w := by
  induction ht with
  | nil r =>
    intro p h
    simp [traceCodes, packCodes] at h
  | cons r t b bs hs hn hf ht ih =>
    intro p h
    change p ∈ packBlock (codeFor r b t) ++ packCodes (traceCodes bs) at h
    rcases List.mem_append.mp h with hl | hr
    · have hslot := code_slots r b t p.symbol (pack_symbol_mem _ p hl)
      exact symbolNumber_bound p w (Nat.lt_of_lt_of_le hslot
        (hw t (first_possible_sound r F t hs).1))
    · exact ih p hr

def symbolWord (ps : List PackedSymbol) : List Nat := ps.map symbolNumber

theorem symbolWord_injective : ∀ ps qs, symbolWord ps = symbolWord qs → ps = qs
  | [], [], _ => rfl
  | [], q :: qs, h => by simp [symbolWord] at h
  | p :: ps, [], h => by simp [symbolWord] at h
  | p :: ps, q :: qs, h => by
    change symbolNumber p :: symbolWord ps = symbolNumber q :: symbolWord qs at h
    have hp := List.cons.inj h
    rw [symbolNumber_injective p q hp.1, symbolWord_injective ps qs hp.2]

/-! ## Pointwise support/transition. No weight hypotheses here. -/
theorem edit_none_off : ∀ (es : List Edit) (x : Nat),
    x ∉ es.map (fun e => e.lit.row) → findEdit es x = none
  | [], _, _ => rfl
  | e :: es, x, h => by
    have he : e.lit.row ≠ x := by
      intro he
      apply h
      change x ∈ e.lit.row :: es.map (fun e => e.lit.row)
      exact List.mem_cons.mpr (Or.inl he.symm)
    have ht : x ∉ es.map (fun e => e.lit.row) := by
      intro ht
      apply h
      change x ∈ e.lit.row :: es.map (fun e => e.lit.row)
      exact List.mem_cons_of_mem _ ht
    simp only [findEdit, he, ite_false]
    exact edit_none_off es x ht

theorem edit_some_on : ∀ (es : List Edit) (x : Nat),
    x ∈ es.map (fun e => e.lit.row) → ∃ e, findEdit es x = some e
  | [], _, h => by simp at h
  | e :: es, x, h => by
    by_cases he : e.lit.row = x
    · exact ⟨e, by simp only [findEdit, he, ite_true]⟩
    · change x ∈ e.lit.row :: es.map (fun e => e.lit.row) at h
      rcases List.mem_cons.mp h with hh | ht
      · exact False.elim (he hh.symm)
      · obtain ⟨v, hv⟩ := edit_some_on es x ht
        exact ⟨v, by simp only [findEdit, he, ite_false, hv]⟩

def rowMask (xs : List Nat) (x : Nat) : Bool :=
  haveI : LawfulBEq Nat := { rfl := of_decide_eq_self_eq_true _, eq_of_beq := of_decide_eq_true }
  if x ∈ xs then true else false

inductive EncodingMove : Bool → RowState → RowState → Prop where
  | keep (r : RowState) : EncodingMove false r r
  | fix (j : Nat) : EncodingMove true (.S j) (.U j)
  | erase (j : Nat) : EncodingMove true (.S j) .E

theorem trace_row_move {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) :
    ∀ x, EncodingMove (rowMask (traceRows bs) x) (r x) (encodeTrace r bs x) := by
  haveI : LawfulBEq Nat := { rfl := of_decide_eq_self_eq_true _, eq_of_beq := of_decide_eq_true }
  induction ht with
  | nil r =>
    intro x
    change EncodingMove (rowMask [] x) (r x) (r x)
    simpa [rowMask] using EncodingMove.keep (r x)
  | cons r t b bs hs hn hf ht ih =>
    intro x
    let blk := makeBlock r b t
    have legal : LegalBlock F r blk := makeBlock_legal F r b t hs hn
    change EncodingMove (rowMask (blockRows blk ++ traceRows bs) x) (r x)
      (patch satState (encodeTrace (patch actualState r (blockEdits blk)) bs) (blockEdits blk) x)
    by_cases hx : x ∈ blockRows blk
    · obtain ⟨e, he⟩ := edit_some_on (blockEdits blk) x hx
      have hmem : x ∈ blockRows blk ++ traceRows bs := List.mem_append.mpr (Or.inl hx)
      have hr := legal.fresh x e he
      simp only [rowMask, hmem, ite_true, patch, he, hr]
      cases hp : e.lit.positive with
      | false => simpa only [satState, hp, Bool.false_eq_true, reduceIte] using EncodingMove.erase e.lit.addr
      | true => simpa only [satState, hp, reduceIte] using EncodingMove.fix e.lit.addr
    · have he := edit_none_off (blockEdits blk) x hx
      have hm : rowMask (blockRows blk ++ traceRows bs) x = rowMask (traceRows bs) x := by
        simp only [rowMask, List.mem_append, hx, false_or]
      have hnext : patch actualState r (blockEdits blk) x = r x := by simp only [patch, he]
      have htail := ih x
      change EncodingMove (rowMask (traceRows bs) x) (patch actualState r (blockEdits blk) x)
        (encodeTrace (patch actualState r (blockEdits blk)) bs x) at htail
      rw [hnext] at htail
      rw [hm]
      -- Reduce only the outer patch; the inner assignment is preserved by the `change`.
      change EncodingMove (rowMask (traceRows bs) x) (r x)
        (match findEdit (blockEdits blk) x with
         | none => encodeTrace (patch actualState r (blockEdits blk)) bs x
         | some e => satState e)
      rw [he]
      exact htail

inductive PRow (L : Nat) : RowState → Prop where
  | fixed (j : Nat) : j < L → PRow L (.U j)
  | free (j : Nat) : j < L → PRow L (.S j)

inductive QRow (L : Nat) : RowState → Prop where
  | empty : QRow L .E
  | fixed (j : Nat) : j < L → QRow L (.U j)
  | free (j : Nat) : j < L → QRow L (.S j)

theorem move_QRow {L : Nat} {c : Bool} {u v : RowState}
    (hm : EncodingMove c u v) (hp : PRow L u) : QRow L v := by
  cases hm <;> cases hp <;> constructor <;> assumption

theorem encoded_Q_support {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) (N L : Nat)
    (hp : ∀ x, x < N → PRow L (r x)) :
    ∀ x, x < N → QRow L (encodeTrace r bs x) :=
  fun x hx => move_QRow (trace_row_move ht x) (hp x hx)

/-! ## Exact product weights. Common one-row denominator is q*L^2.
A = (q-a)*L, B = A-q. The base margin implies q*L ≤ 2*B.
Use B^N uniformly for all rows rather than only unchanged U rows.
-/
def fixedP (a q L : Nat) : Nat := (q - a) * L
def fixedQ (a q L : Nat) : Nat := fixedP a q L - q

def rowP (a q L : Nat) : RowState → Nat
  | .E => 0
  | .U _ => fixedP a q L
  | .S _ => a * L

def rowQ (a q L : Nat) : RowState → Nat
  | .E => q * L
  | .U _ => fixedQ a q L
  | .S _ => a * L

def factorP (a q L : Nat) (c : Bool) : Nat :=
  if c then q * fixedQ a q L else fixedQ a q L

def factorQ (a q L : Nat) (c : Bool) : Nat :=
  if c then (2 * a) * fixedP a q L else fixedP a q L

theorem row_transport (a q L : Nat) (hmarg : q * L ≤ 2 * fixedQ a q L)
    {c : Bool} {u v : RowState} (hm : EncodingMove c u v) :
    factorP a q L c * rowP a q L u ≤ factorQ a q L c * rowQ a q L v := by
  have hBA : fixedQ a q L ≤ fixedP a q L := Nat.sub_le _ _
  cases hm with
  | keep =>
    cases u with
    | E => simp [factorP, factorQ, rowP, rowQ]
    | U j =>
      simp only [factorP, factorQ, rowP, rowQ, Bool.false_eq_true, reduceIte]
      exact Nat.le_of_eq (Nat.mul_comm _ _)
    | S j =>
      simp only [factorP, factorQ, rowP, rowQ, Bool.false_eq_true, reduceIte]
      exact Nat.mul_le_mul_right _ hBA
  | fix j =>
    have h : q * (a * L) ≤ (2*a) * fixedQ a q L := by
      calc
        q * (a*L) = a * (q*L) := Nat.mul_left_comm _ _ _
        _ ≤ a * (2 * fixedQ a q L) := Nat.mul_le_mul_left a hmarg
        _ = (2*a) * fixedQ a q L := (Nat.mul_left_comm a 2 _).trans (Nat.mul_assoc _ _ _).symm
    have hmul := Nat.mul_le_mul hBA h
    simpa only [factorP, factorQ, rowP, rowQ, reduceIte,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
  | erase j =>
    have ha : a ≤ 2*a := by omega
    have h : q * (a*L) ≤ (2*a) * (q*L) := by
      calc
        q * (a*L) = a*(q*L) := Nat.mul_left_comm _ _ _
        _ ≤ (2*a)*(q*L) := Nat.mul_le_mul_right _ ha
    have hmul := Nat.mul_le_mul hBA h
    simpa only [factorP, factorQ, rowP, rowQ, reduceIte,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul

def maskCount (mask : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => maskCount mask n + bitNat (mask n)

def productRows (W : RowState → Nat) (r : Assignment) : Nat → Nat
  | 0 => 1
  | n + 1 => W (r n) * productRows W r n

theorem product_transport (a q L : Nat) (hmarg : q * L ≤ 2 * fixedQ a q L)
    (mask : Nat → Bool) (r z : Assignment) :
    ∀ n, (∀ x, x < n → EncodingMove (mask x) (r x) (z x)) →
    q^(maskCount mask n) * (fixedQ a q L)^n * productRows (rowP a q L) r n ≤
      (2*a)^(maskCount mask n) * (fixedP a q L)^n * productRows (rowQ a q L) z n
  | 0, _ => by simp [maskCount, productRows]
  | n + 1, h => by
    have hi := product_transport a q L hmarg mask r z n
      (fun x hx => h x (Nat.lt_trans hx (Nat.lt_succ_self n)))
    have hr := row_transport a q L hmarg (h n (Nat.lt_succ_self n))
    have hmul := Nat.mul_le_mul hi hr
    cases hm : mask n with
    | false =>
      simpa only [maskCount, productRows, hm, bitNat, factorP, factorQ,
        Bool.false_eq_true, reduceIte, Nat.add_zero, Nat.pow_succ,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
    | true =>
      simpa only [maskCount, productRows, hm, bitNat, factorP, factorQ,
        reduceIte, Nat.pow_succ,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul

/-! ## Counting changed rows without summing over a function-valued domain. -/
theorem rowMask_cons_bit (x y : Nat) (xs : List Nat) (h : x ∉ xs) :
    bitNat (rowMask (x :: xs) y) =
      bitNat (rowMask xs y) + (if y = x then 1 else 0) := by
  haveI : LawfulBEq Nat := { rfl := of_decide_eq_self_eq_true _, eq_of_beq := of_decide_eq_true }
  by_cases he : y = x
  · subst y
    simp [rowMask, bitNat, h]
  · simp only [rowMask, List.mem_cons, he, false_or, ite_false, Nat.add_zero]

theorem maskCount_cons (x : Nat) (xs : List Nat) (h : x ∉ xs) :
    ∀ n, maskCount (rowMask (x :: xs)) n =
      maskCount (rowMask xs) n + (if x < n then 1 else 0)
  | 0 => by simp [maskCount]
  | n + 1 => by
    simp only [maskCount, maskCount_cons x xs h n, rowMask_cons_bit x n xs h]
    by_cases hlt : x < n
    · have hnext : x < n+1 := by omega
      have hne : n ≠ x := by omega
      simp only [hlt, hnext, hne, ite_true, ite_false] <;> omega
    · by_cases he : n = x
      · subst n
        simp only [Nat.lt_irrefl, Nat.lt_succ_self, ite_true, ite_false]
        omega
      · have hnext : ¬ x < n+1 := by omega
        simp only [hlt, he, hnext, ite_false] <;> omega

theorem maskCount_empty : ∀ n, maskCount (rowMask []) n = 0
  | 0 => rfl
  | n + 1 => by
    have h : rowMask [] n = false := by simp [rowMask]
    simp only [maskCount, h, bitNat, Bool.false_eq_true, reduceIte, Nat.add_zero,
      maskCount_empty n]

theorem maskCount_length (n : Nat) : ∀ xs : List Nat,
    xs.Nodup → (∀ x, x ∈ xs → x < n) → maskCount (rowMask xs) n = xs.length
  | [], _, _ => maskCount_empty n
  | x :: xs, hn, hb => by
    have hh := List.nodup_cons.mp hn
    have hx := hb x (List.Mem.head xs)
    have ht := maskCount_length n xs hh.2 (fun y hy => hb y (List.mem_cons_of_mem x hy))
    rw [maskCount_cons x xs hh.1, ht]
    simp only [hx, ite_true, List.length_cons]

theorem trace_in_domain {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) (N : Nat) (h : FixedTail N r) :
    ∀ x, x ∈ traceRows bs → x < N := by
  intro x hx
  by_cases hb : x < N
  · exact hb
  · obtain ⟨j, hj⟩ := trace_row_free ht x hx
    have he := h x (by omega)
    rw [he] at hj
    cases hj

theorem trace_maskCount {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) (hn : Normalized F) (N : Nat) (h : FixedTail N r) :
    maskCount (rowMask (traceRows bs)) N = traceCost bs :=
  (maskCount_length N (traceRows bs) (trace_rows_distinct ht hn)
    (trace_in_domain ht N h)).trans (trace_rows_cost ht)

theorem trace_weight_transport {F : DNF} {r : Assignment} {bs : List Block}
    (ht : QueryTrace F r bs) (hn : Normalized F) (N a q L : Nat)
    (htail : FixedTail N r) (hmarg : q * L ≤ 2 * fixedQ a q L) :
    q^(traceCost bs) * (fixedQ a q L)^N * productRows (rowP a q L) r N ≤
      (2*a)^(traceCost bs) * (fixedP a q L)^N *
        productRows (rowQ a q L) (encodeTrace r bs) N := by
  have h := product_transport a q L hmarg (rowMask (traceRows bs)) r
    (encodeTrace r bs) N (fun x _ => trace_row_move ht x)
  rw [trace_maskCount ht hn N htail] at h
  exact h


theorem margin_from_scaled (a q L : Nat) (ha : a ≤ q)
    (h : 2*(a*L + q) ≤ q*L) : q*L ≤ 2*fixedQ a q L := by
  have he : fixedP a q L + a*L = q*L := by
    unfold fixedP
    rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  have hq : q ≤ fixedP a q L := by omega
  have hb : fixedQ a q L + q = fixedP a q L := Nat.sub_add_cancel hq
  omega

/-- The deterministic finite key and the exact weight relation at a bad input.
This is the pointwise theorem needed by the remaining finite sum argument. -/
theorem selected_transport (F : DNF) (r : Assignment) (N a q L w s : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (hp : 0 < s)
    (hd : s ≤ cdtDepth (canonicalCDT F r)) (htail : FixedTail N r)
    (hmarg : q*L ≤ 2*fixedQ a q L) :
    let bs := selectedPrefix F r s
    let t := (packCodes (traceCodes bs)).length
    s ≤ t ∧ t < s+w ∧
    q^t * (fixedQ a q L)^N * productRows (rowP a q L) r N ≤
      (2*a)^t * (fixedP a q L)^N *
        productRows (rowQ a q L) (encodeTrace r bs) N := by
  obtain ⟨ht, hlo, hhi⟩ := selectedPrefix_spec F r w s hn hw hp hd
  simp only [packed_cost]
  exact ⟨hlo, hhi, trace_weight_transport ht hn N a q L htail hmarg⟩

#print axioms chooseBranch_depth
#print axioms chooseTrace_spec
#print axioms cutTrace_spec
#print axioms selectedPrefix_spec
#print axioms snapshot_length
#print axioms snapshot_agrees
#print axioms snapshot_injective
#print axioms encoded_fixedTail
#print axioms finiteKey_injective
#print axioms selectedKey_injective
#print axioms pack_symbol_mem
#print axioms packed_alphabet
#print axioms symbolWord_injective
#print axioms edit_none_off
#print axioms edit_some_on
#print axioms trace_row_move
#print axioms move_QRow
#print axioms encoded_Q_support
#print axioms row_transport
#print axioms product_transport
#print axioms rowMask_cons_bit
#print axioms maskCount_cons
#print axioms maskCount_empty
#print axioms maskCount_length
#print axioms trace_in_domain
#print axioms trace_maskCount
#print axioms trace_weight_transport
#print axioms margin_from_scaled
#print axioms selected_transport

end GlobalSingletonEncoding

/-! G1d.4 (G1e): finite enumeration and weighted image summation.
All weights are natural numbers. No equality test on function-valued states,
probability normalization by division, or choice of a preimage is needed.
-/
namespace GlobalSingletonEncoding

/-! Generic finite sum and injective transport. -/
def massSum {α : Type} (W : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => W x + massSum W xs

theorem massSum_append {α : Type} (W : α → Nat) : ∀ xs ys : List α,
    massSum W (xs ++ ys) = massSum W xs + massSum W ys
  | [], ys => by simp [massSum]
  | x :: xs, ys => by
    simp only [List.cons_append, massSum, massSum_append W xs ys, Nat.add_assoc]

theorem massSum_map {α β : Type} (W : β → Nat) (f : α → β) : ∀ xs : List α,
    massSum W (xs.map f) = massSum (fun x => W (f x)) xs
  | [] => rfl
  | x :: xs => by simp only [List.map, massSum, massSum_map W f xs]

theorem massSum_scale {α : Type} (W : α → Nat) (k : Nat) : ∀ xs : List α,
    massSum (fun x => k * W x) xs = k * massSum W xs
  | [] => by simp [massSum]
  | x :: xs => by simp only [massSum, massSum_scale W k xs, Nat.mul_add]

theorem massSum_const {α : Type} (k : Nat) : ∀ xs : List α,
    massSum (fun _ => k) xs = k * xs.length
  | [] => by simp [massSum]
  | x :: xs => by
    simp only [massSum, massSum_const k xs, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem massSum_congr {α : Type} (W V : α → Nat) : ∀ xs : List α,
    (∀ x, x ∈ xs → W x = V x) → massSum W xs = massSum V xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [massSum, h x (List.Mem.head xs),
      massSum_congr W V xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem split_at_member {α : Type} (x : α) : ∀ xs : List α,
    x ∈ xs → ∃ pre post, xs = pre ++ x :: post
  | [], h => by simp at h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with he | ht
    · subst y
      exact ⟨[], ys, rfl⟩
    · obtain ⟨pre, post, hp⟩ := split_at_member x ys ht
      exact ⟨y :: pre, post, congrArg (fun z => y :: z) hp⟩

theorem mem_without_middle {α : Type} (x y : α) (pre post : List α)
    (hne : x ≠ y) (h : x ∈ pre ++ y :: post) : x ∈ pre ++ post := by
  rcases List.mem_append.mp h with hl | hr
  · exact List.mem_append.mpr (Or.inl hl)
  · rcases List.mem_cons.mp hr with he | ht
    · exact False.elim (hne he)
    · exact List.mem_append.mpr (Or.inr ht)

/-- Target enumeration may contain duplicates; it is a nonnegative budget.
Source enumeration must be duplicate-free and the map injective on it. -/
theorem massSum_injective_transport {α β : Type} (f : α → β)
    (U : α → Nat) (V : β → Nat) : ∀ (xs : List α) (ys : List β),
    xs.Nodup →
    (∀ x, x ∈ xs → f x ∈ ys) →
    (∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) →
    (∀ x, x ∈ xs → U x ≤ V (f x)) → massSum U xs ≤ massSum V ys
  | [], ys, _, _, _, _ => Nat.zero_le _
  | x :: xs, ys, hn, hm, hi, hw => by
    have hnd := List.nodup_cons.mp hn
    obtain ⟨pre, post, he⟩ := split_at_member (f x) ys (hm x (List.Mem.head xs))
    have hmem : ∀ y, y ∈ xs → f y ∈ pre ++ post := by
      intro y hy
      have hne : f y ≠ f x := by
        intro hh
        have hyx := hi y x (List.mem_cons_of_mem x hy) (List.Mem.head xs) hh
        apply hnd.1
        rw [← hyx]
        exact hy
      apply mem_without_middle (f y) (f x) pre post hne
      rw [← he]
      exact hm y (List.mem_cons_of_mem x hy)
    have ht := massSum_injective_transport f U V xs (pre ++ post) hnd.2 hmem
      (fun y z hy hz hh => hi y z (List.mem_cons_of_mem x hy) (List.mem_cons_of_mem x hz) hh)
      (fun y hy => hw y (List.mem_cons_of_mem x hy))
    have hx := hw x (List.Mem.head xs)
    rw [massSum_append] at ht
    rw [he, massSum_append]
    change U x + massSum U xs ≤ massSum V pre + (V (f x) + massSum V post)
    omega

/-! Duplicate-free finite word universes. -/
def prependWords {α : Type} (a : α) (ws : List (List α)) : List (List α) :=
  ws.map (fun xs => a :: xs)

def expandWords {α : Type} : List α → List (List α) → List (List α)
  | [], _ => []
  | a :: as, ws => prependWords a ws ++ expandWords as ws

def finiteWords {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => expandWords alphabet (finiteWords alphabet n)

theorem prependWords_mem {α : Type} (a : α) (ws : List (List α)) (v : List α) :
    v ∈ prependWords a ws ↔ ∃ xs, xs ∈ ws ∧ v = a :: xs := by
  constructor
  · intro h
    change v ∈ ws.map (fun xs => a :: xs) at h
    obtain ⟨xs, hx, he⟩ := List.mem_map.mp h
    exact ⟨xs, hx, he.symm⟩
  · rintro ⟨xs, hx, rfl⟩
    change a :: xs ∈ ws.map (fun ys => a :: ys)
    exact List.mem_map.mpr ⟨xs, hx, rfl⟩

theorem expandWords_mem {α : Type} : ∀ (as : List α) (ws : List (List α)) (v : List α),
    v ∈ expandWords as ws ↔ ∃ a xs, a ∈ as ∧ xs ∈ ws ∧ v = a :: xs
  | [], ws, v => by simp [expandWords]
  | a :: as, ws, v => by
    constructor
    · intro h
      change v ∈ prependWords a ws ++ expandWords as ws at h
      rcases List.mem_append.mp h with hl | hr
      · obtain ⟨xs, hx, he⟩ := (prependWords_mem a ws v).mp hl
        exact ⟨a, xs, List.Mem.head as, hx, he⟩
      · obtain ⟨b, xs, hb, hx, he⟩ := (expandWords_mem as ws v).mp hr
        exact ⟨b, xs, List.mem_cons_of_mem a hb, hx, he⟩
    · rintro ⟨b, xs, hb, hx, he⟩
      change v ∈ prependWords a ws ++ expandWords as ws
      rcases List.mem_cons.mp hb with hh | ht
      · subst b
        exact List.mem_append.mpr (Or.inl ((prependWords_mem a ws v).mpr ⟨xs, hx, he⟩))
      · exact List.mem_append.mpr (Or.inr ((expandWords_mem as ws v).mpr ⟨b, xs, ht, hx, he⟩))

theorem finiteWords_mem {α : Type} (as : List α) : ∀ n (v : List α),
    v ∈ finiteWords as n ↔ v.length = n ∧ (∀ x, x ∈ v → x ∈ as)
  | 0, v => by
    cases v with
    | nil =>
      exact ⟨fun _ => ⟨rfl, fun _ hx => False.elim (List.not_mem_nil hx)⟩,
        fun _ => List.Mem.head []⟩
    | cons x xs =>
      constructor
      · intro h
        change x :: xs ∈ [[]] at h
        rcases List.mem_cons.mp h with he | hn
        · cases he
        · exact False.elim (List.not_mem_nil hn)
      · intro h
        exact False.elim (Nat.noConfusion h.1)
  | n + 1, v => by
    constructor
    · intro h
      obtain ⟨a, xs, ha, hx, he⟩ := (expandWords_mem as (finiteWords as n) v).mp h
      subst v
      obtain ⟨hlen, hall⟩ := (finiteWords_mem as n xs).mp hx
      refine ⟨by simp only [List.length_cons, hlen], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | ht
      · subst x; exact ha
      · exact hall x ht
    · rintro ⟨hlen, hall⟩
      cases v with
      | nil => exact False.elim (Nat.noConfusion hlen)
      | cons a xs =>
        have hn : xs.length = n := Nat.succ.inj hlen
        have ha := hall a (List.Mem.head xs)
        have hx := (finiteWords_mem as n xs).mpr ⟨hn, fun x hx => hall x (List.mem_cons_of_mem a hx)⟩
        exact (expandWords_mem as (finiteWords as n) (a :: xs)).mpr ⟨a, xs, ha, hx, rfl⟩

theorem nodup_append_disjoint {α : Type} : ∀ (xs ys : List α),
    xs.Nodup → ys.Nodup → (∀ x, x ∈ xs → x ∉ ys) → (xs ++ ys).Nodup
  | [], ys, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hd => by
    have h := List.nodup_cons.mp hx
    apply List.nodup_cons.mpr
    refine ⟨?_, nodup_append_disjoint xs ys h.2 hy (fun z hz => hd z (List.mem_cons_of_mem x hz))⟩
    intro hm
    rcases List.mem_append.mp hm with hl | hr
    · exact h.1 hl
    · exact hd x (List.Mem.head xs) hr

theorem prependWords_nodup {α : Type} (a : α) : ∀ ws : List (List α),
    ws.Nodup → (prependWords a ws).Nodup
  | [], _ => by simp [prependWords]
  | x :: xs, hn => by
    have h := List.nodup_cons.mp hn
    change ((a :: x) :: prependWords a xs).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_, prependWords_nodup a xs h.2⟩
    intro hm
    obtain ⟨y, hy, he⟩ := (prependWords_mem a xs (a :: x)).mp hm
    apply h.1
    rw [(List.cons.inj he).2]
    exact hy

theorem expandWords_nodup {α : Type} : ∀ (as : List α) (ws : List (List α)),
    as.Nodup → ws.Nodup → (expandWords as ws).Nodup
  | [], _, _, _ => by simp [expandWords]
  | a :: as, ws, ha, hw => by
    have h := List.nodup_cons.mp ha
    change (prependWords a ws ++ expandWords as ws).Nodup
    apply nodup_append_disjoint _ _ (prependWords_nodup a ws hw) (expandWords_nodup as ws h.2 hw)
    intro v hv hm
    obtain ⟨xs, _, he⟩ := (prependWords_mem a ws v).mp hv
    obtain ⟨b, ys, hb, _, hf⟩ := (expandWords_mem as ws v).mp hm
    apply h.1
    rw [(List.cons.inj (he.symm.trans hf)).1]
    exact hb

theorem finiteWords_nodup {α : Type} (as : List α) (ha : as.Nodup) : ∀ n,
    (finiteWords as n).Nodup
  | 0 => by simp [finiteWords]
  | n + 1 => expandWords_nodup as _ ha (finiteWords_nodup as ha n)

def wordWeight {α : Type} (W : α → Nat) : List α → Nat
  | [] => 1
  | x :: xs => W x * wordWeight W xs

theorem expandWords_weight {α : Type} (W : α → Nat) : ∀ (as : List α) (ws : List (List α)),
    massSum (wordWeight W) (expandWords as ws) = massSum W as * massSum (wordWeight W) ws
  | [], ws => by simp [expandWords, massSum]
  | a :: as, ws => by
    simp only [expandWords, massSum_append, prependWords, massSum_map, wordWeight,
      massSum_scale, expandWords_weight W as ws, massSum, Nat.add_mul]

theorem finiteWords_weight {α : Type} (W : α → Nat) (as : List α) : ∀ n,
    massSum (wordWeight W) (finiteWords as n) = (massSum W as)^n
  | 0 => by simp [finiteWords, massSum, wordWeight]
  | n + 1 => by
    simp only [finiteWords, expandWords_weight, finiteWords_weight W as n, Nat.pow_succ,
      Nat.mul_comm]

theorem expandWords_length {α : Type} : ∀ (as : List α) (ws : List (List α)),
    (expandWords as ws).length = as.length * ws.length
  | [], ws => by simp [expandWords]
  | a :: as, ws => by
    simp only [expandWords, List.length_append, prependWords, List.length_map,
      expandWords_length as ws, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem finiteWords_length {α : Type} (as : List α) : ∀ n,
    (finiteWords as n).length = as.length^n
  | 0 => rfl
  | n + 1 => by
    simp only [finiteWords, expandWords_length, finiteWords_length as n, Nat.pow_succ, Nat.mul_comm]

/-! Enumerations of P and Q; addresses are exactly [0,L). -/
def pAlphabet : Nat → List RowState
  | 0 => []
  | n + 1 => .U n :: .S n :: pAlphabet n

def qAlphabet (L : Nat) : List RowState := .E :: pAlphabet L

theorem pAlphabet_mem : ∀ L r, r ∈ pAlphabet L ↔ PRow L r
  | 0, r => by
    constructor
    · intro h; simp [pAlphabet] at h
    · intro h; cases h <;> omega
  | L + 1, r => by
    constructor
    · intro h
      change r ∈ RowState.U L :: RowState.S L :: pAlphabet L at h
      rcases List.mem_cons.mp h with he | ht
      · subst r; exact .fixed L (Nat.lt_succ_self L)
      · rcases List.mem_cons.mp ht with he | ht
        · subst r; exact .free L (Nat.lt_succ_self L)
        · have hp := (pAlphabet_mem L r).mp ht
          cases hp with
          | fixed j hj => exact .fixed j (by omega)
          | free j hj => exact .free j (by omega)
    · intro hp
      change r ∈ RowState.U L :: RowState.S L :: pAlphabet L
      cases hp with
      | fixed j hj =>
        by_cases he : j = L
        · subst j; exact List.Mem.head _
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((pAlphabet_mem L _).mpr (.fixed j (by omega))))
      | free j hj =>
        by_cases he : j = L
        · subst j; exact List.mem_cons_of_mem _ (List.Mem.head _)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((pAlphabet_mem L _).mpr (.free j (by omega))))

theorem qAlphabet_mem (L : Nat) (r : RowState) : r ∈ qAlphabet L ↔ QRow L r := by
  constructor
  · intro h
    change r ∈ RowState.E :: pAlphabet L at h
    rcases List.mem_cons.mp h with he | ht
    · subst r; exact .empty
    · have hp := (pAlphabet_mem L r).mp ht
      cases hp with
      | fixed j hj => exact .fixed j hj
      | free j hj => exact .free j hj
  · intro h
    cases h with
    | empty => exact List.Mem.head _
    | fixed j hj => exact List.mem_cons_of_mem _ ((pAlphabet_mem L _).mpr (.fixed j hj))
    | free j hj => exact List.mem_cons_of_mem _ ((pAlphabet_mem L _).mpr (.free j hj))

theorem pAlphabet_nodup : ∀ L, (pAlphabet L).Nodup
  | 0 => by simp [pAlphabet]
  | L + 1 => by
    change (RowState.U L :: RowState.S L :: pAlphabet L).Nodup
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_cons.mp h with he | ht
      · cases he
      · have hp := (pAlphabet_mem L _).mp ht
        cases hp <;> omega
    · apply List.nodup_cons.mpr
      refine ⟨?_, pAlphabet_nodup L⟩
      intro h
      have hp := (pAlphabet_mem L _).mp h
      cases hp <;> omega

theorem qAlphabet_nodup (L : Nat) : (qAlphabet L).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, pAlphabet_nodup L⟩
  intro h
  have hp := (pAlphabet_mem L _).mp h
  cases hp

def digitAlphabet : Nat → List Nat
  | 0 => []
  | n + 1 => n :: digitAlphabet n

theorem digitAlphabet_mem : ∀ n x, x ∈ digitAlphabet n ↔ x < n
  | 0, x => by simp [digitAlphabet]
  | n + 1, x => by
    change x ∈ n :: digitAlphabet n ↔ x < n + 1
    rw [List.mem_cons, digitAlphabet_mem n x]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ Nat.lt_succ_self n) Nat.lt_succ_of_lt,
      fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim Or.inr Or.inl⟩

theorem digitAlphabet_length : ∀ n, (digitAlphabet n).length = n
  | 0 => rfl
  | n + 1 => by simp only [digitAlphabet, List.length_cons, digitAlphabet_length n]

theorem digitAlphabet_nodup : ∀ n, (digitAlphabet n).Nodup
  | 0 => by simp [digitAlphabet]
  | n + 1 => by
    apply List.nodup_cons.mpr
    exact ⟨fun h => Nat.lt_irrefl n ((digitAlphabet_mem n n).mp h), digitAlphabet_nodup n⟩

/-- Sum over an address range when the U/S weights are address-independent. -/
theorem pAlphabet_weight (W : RowState → Nat) (u v : Nat)
    (hu : ∀ j, W (.U j) = u) (hv : ∀ j, W (.S j) = v) : ∀ n,
    massSum W (pAlphabet n) = n * (u + v)
  | 0 => by simp [pAlphabet, massSum]
  | n + 1 => by
    simp only [pAlphabet, massSum, hu, hv, pAlphabet_weight W u v hu hv n, Nat.succ_mul]
    omega

def rowDenominator (q L : Nat) : Nat := q * L * L

theorem fixedP_add_free (a q L : Nat) (ha : a ≤ q) :
    fixedP a q L + a * L = q * L := by
  unfold fixedP
  rw [← Nat.add_mul, Nat.sub_add_cancel ha]

theorem pAlphabet_normalized (a q L : Nat) (ha : a ≤ q) :
    massSum (rowP a q L) (pAlphabet L) = rowDenominator q L := by
  rw [pAlphabet_weight (rowP a q L) (fixedP a q L) (a*L) (fun _ => rfl) (fun _ => rfl) L,
    fixedP_add_free a q L ha]
  unfold rowDenominator
  ac_rfl

theorem qAlphabet_normalized (a q L : Nat) (ha : a ≤ q) (hq : q ≤ fixedP a q L) :
    massSum (rowQ a q L) (qAlphabet L) = rowDenominator q L := by
  change q*L + massSum (rowQ a q L) (pAlphabet L) = rowDenominator q L
  rw [pAlphabet_weight (rowQ a q L) (fixedQ a q L) (a*L) (fun _ => rfl) (fun _ => rfl) L]
  have h : q + (fixedQ a q L + a*L) = q*L := by
    have hb : fixedQ a q L + q = fixedP a q L := Nat.sub_add_cancel hq
    have hp := fixedP_add_free a q L ha
    omega
  calc
    q*L + L*(fixedQ a q L + a*L) = L*(q + (fixedQ a q L + a*L)) := by
      rw [Nat.mul_comm q L, ← Nat.mul_add]
    _ = L*(q*L) := congrArg (fun k => L*k) h
    _ = rowDenominator q L := by unfold rowDenominator; ac_rfl

theorem pUniverse_normalized (a q L N : Nat) (ha : a ≤ q) :
    massSum (wordWeight (rowP a q L)) (finiteWords (pAlphabet L) N) = (rowDenominator q L)^N := by
  rw [finiteWords_weight, pAlphabet_normalized a q L ha]

theorem qUniverse_normalized (a q L N : Nat) (ha : a ≤ q) (hq : q ≤ fixedP a q L) :
    massSum (wordWeight (rowQ a q L)) (finiteWords (qAlphabet L) N) = (rowDenominator q L)^N := by
  rw [finiteWords_weight, qAlphabet_normalized a q L ha hq]

/-! Descending finite snapshots and their total function realization. -/
def realizeRows : List RowState → Assignment
  | [], _ => .E
  | x :: xs, i => if i = xs.length then x else realizeRows xs i

theorem realizeRows_tail : ∀ (xs : List RowState) (i : Nat), xs.length ≤ i → realizeRows xs i = .E
  | [], i, _ => rfl
  | x :: xs, i, hi => by
    have hne : i ≠ xs.length := by simp only [List.length_cons] at hi; omega
    simp only [realizeRows, hne, ite_false]
    exact realizeRows_tail xs i (by simp only [List.length_cons] at hi; omega)

theorem realizeRows_mem : ∀ (xs : List RowState) i,
    i < xs.length → realizeRows xs i ∈ xs
  | [], i, h => by simp at h
  | x :: xs, i, hi => by
    by_cases he : i = xs.length
    · simp only [realizeRows, he, ite_true]
      exact List.Mem.head xs
    · simp only [realizeRows, he, ite_false]
      exact List.mem_cons_of_mem x (realizeRows_mem xs i (by simp only [List.length_cons] at hi; omega))

theorem snapshot_congr_below : ∀ n (r z : Assignment),
    (∀ i, i < n → r i = z i) → snapshot n r = snapshot n z
  | 0, _, _, _ => rfl
  | n + 1, r, z, h => by
    simp only [snapshot, h n (Nat.lt_succ_self n),
      snapshot_congr_below n r z (fun i hi => h i (by omega))]

theorem snapshot_realizeRows : ∀ xs : List RowState, snapshot xs.length (realizeRows xs) = xs
  | [] => rfl
  | x :: xs => by
    change realizeRows (x :: xs) xs.length :: snapshot xs.length (realizeRows (x :: xs)) = x :: xs
    have h : snapshot xs.length (realizeRows (x :: xs)) = snapshot xs.length (realizeRows xs) :=
      snapshot_congr_below _ _ _ (fun i hi => by simp only [realizeRows, show i ≠ xs.length by omega, ite_false])
    rw [h, snapshot_realizeRows xs]
    simp [realizeRows]

theorem snapshot_mem_below : ∀ n (r : Assignment) (z : RowState),
    z ∈ snapshot n r → ∃ i, i < n ∧ r i = z
  | 0, _, _, h => by simp [snapshot] at h
  | n + 1, r, z, h => by
    change z ∈ r n :: snapshot n r at h
    rcases List.mem_cons.mp h with he | ht
    · exact ⟨n, Nat.lt_succ_self n, he.symm⟩
    · obtain ⟨i, hi, he⟩ := snapshot_mem_below n r z ht
      exact ⟨i, by omega, he⟩

theorem snapshot_weight (W : RowState → Nat) (r : Assignment) : ∀ n,
    wordWeight W (snapshot n r) = productRows W r n
  | 0 => rfl
  | n + 1 => by simp only [snapshot, wordWeight, productRows, snapshot_weight W r n]

/-! Cartesian target budget; code count is exactly (4*w)^t. -/
def pairUniverse {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x,y)) ++ pairUniverse xs ys

theorem pairUniverse_mem {α β : Type} : ∀ (xs : List α) (ys : List β) x y,
    x ∈ xs → y ∈ ys → (x,y) ∈ pairUniverse xs ys
  | [], _, _, _, hx, _ => by simp at hx
  | z :: zs, ys, x, y, hx, hy => by
    change (x,y) ∈ ys.map (fun v => (z,v)) ++ pairUniverse zs ys
    rcases List.mem_cons.mp hx with he | ht
    · subst x
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y, hy, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (pairUniverse_mem zs ys x y ht hy))

theorem pairUniverse_weight {α β : Type} (W : α → Nat) : ∀ (xs : List α) (ys : List β),
    massSum (fun z : α × β => W z.1) (pairUniverse xs ys) = ys.length * massSum W xs
  | [], ys => by simp [pairUniverse, massSum]
  | x :: xs, ys => by
    simp only [pairUniverse, massSum_append, massSum_map, massSum_const,
      pairUniverse_weight W xs ys, massSum, Nat.mul_add, Nat.mul_comm (W x) ys.length]

def keyUniverse (N L w t : Nat) : List (List RowState × List Nat) :=
  pairUniverse (finiteWords (qAlphabet L) N) (finiteWords (digitAlphabet (4*w)) t)

theorem keyUniverse_weight (a q L N w t : Nat) (ha : a ≤ q) (hq : q ≤ fixedP a q L) :
    massSum (fun k => wordWeight (rowQ a q L) k.1) (keyUniverse N L w t) =
      (4*w)^t * (rowDenominator q L)^N := by
  unfold keyUniverse
  rw [pairUniverse_weight, finiteWords_length, digitAlphabet_length, qUniverse_normalized a q L N ha hq]

/-! Filtered source universe and bucket transport. -/
def keepItems {α : Type} (test : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if test x then x :: keepItems test xs else keepItems test xs

theorem keepItems_mem {α : Type} (test : α → Bool) : ∀ (xs : List α) x,
    x ∈ keepItems test xs ↔ x ∈ xs ∧ test x = true
  | [], x => by simp [keepItems]
  | y :: ys, x => by
    cases h : test y with
    | false =>
      simp only [keepItems, h, Bool.false_eq_true, reduceIte, keepItems_mem test ys x, List.mem_cons]
      constructor
      · intro h; exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨he | ht, hx⟩
        · subst x; rw [h] at hx; cases hx
        · exact ⟨ht, hx⟩
    | true =>
      simp only [keepItems, h, reduceIte, List.mem_cons, keepItems_mem test ys x]
      constructor
      · rintro (he | ⟨ht, hx⟩)
        · subst x; exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr ht, hx⟩
      · rintro ⟨he | ht, hx⟩
        · exact Or.inl he
        · exact Or.inr ⟨ht,hx⟩

theorem keepItems_nodup {α : Type} (test : α → Bool) : ∀ xs : List α,
    xs.Nodup → (keepItems test xs).Nodup
  | [], _ => by simp [keepItems]
  | x :: xs, hn => by
    have h := List.nodup_cons.mp hn
    cases ht : test x with
    | false => simpa only [keepItems, ht, Bool.false_eq_true, reduceIte] using keepItems_nodup test xs h.2
    | true =>
      simp only [keepItems, ht, reduceIte]
      apply List.nodup_cons.mpr
      exact ⟨fun hm => h.1 ((keepItems_mem test xs x).mp hm).1, keepItems_nodup test xs h.2⟩

def numericKey (F : DNF) (N s : Nat) (xs : List RowState) : List RowState × List Nat :=
  let r := realizeRows xs
  let k := finiteKey N r (selectedPrefix F r s)
  (k.1, symbolWord k.2)

def inBucket (F : DNF) (s t : Nat) (xs : List RowState) : Bool :=
  decide (s ≤ cdtDepth (canonicalCDT F (realizeRows xs)) ∧
    (packCodes (traceCodes (selectedPrefix F (realizeRows xs) s))).length = t)

def bucketUniverse (F : DNF) (N L s t : Nat) : List (List RowState) :=
  keepItems (inBucket F s t) (finiteWords (pAlphabet L) N)

def bucketMass (F : DNF) (a q L N s t : Nat) : Nat :=
  massSum (wordWeight (rowP a q L)) (bucketUniverse F N L s t)

theorem bucket_data (F : DNF) (N L s t : Nat) (xs : List RowState)
    (h : xs ∈ bucketUniverse F N L s t) :
    xs.length = N ∧ (∀ x, x ∈ xs → PRow L x) ∧
    s ≤ cdtDepth (canonicalCDT F (realizeRows xs)) ∧
    (packCodes (traceCodes (selectedPrefix F (realizeRows xs) s))).length = t := by
  obtain ⟨hm, hb⟩ := (keepItems_mem (inBucket F s t) (finiteWords (pAlphabet L) N) xs).mp h
  obtain ⟨hl, ha⟩ := (finiteWords_mem (pAlphabet L) N xs).mp hm
  have hh : s ≤ cdtDepth (canonicalCDT F (realizeRows xs)) ∧
      (packCodes (traceCodes (selectedPrefix F (realizeRows xs) s))).length = t := of_decide_eq_true hb
  exact ⟨hl, fun x hx => (pAlphabet_mem L x).mp (ha x hx), hh.1, hh.2⟩

theorem bucket_nodup (F : DNF) (N L s t : Nat) : (bucketUniverse F N L s t).Nodup :=
  keepItems_nodup _ _ (finiteWords_nodup (pAlphabet L) (pAlphabet_nodup L) N)

theorem numericKey_support (F : DNF) (N L w s t : Nat) (xs : List RowState)
    (hn : Normalized F) (hw : WidthBound F w) (hs : 0 < s)
    (hm : xs ∈ bucketUniverse F N L s t) : numericKey F N s xs ∈ keyUniverse N L w t := by
  obtain ⟨hl, hp, hd, ht⟩ := bucket_data F N L s t xs hm
  let r := realizeRows xs
  let bs := selectedPrefix F r s
  have htr : QueryTrace F r bs := (selectedPrefix_spec F r w s hn hw hs hd).1
  have hr : ∀ i, i < N → PRow L (r i) := by
    intro i hi
    exact hp _ (realizeRows_mem xs i (by omega))
  have hq := encoded_Q_support htr N L hr
  change (snapshot N (encodeTrace r bs), symbolWord (packCodes (traceCodes bs))) ∈
    pairUniverse (finiteWords (qAlphabet L) N) (finiteWords (digitAlphabet (4*w)) t)
  apply pairUniverse_mem
  · apply (finiteWords_mem (qAlphabet L) N _).mpr
    refine ⟨snapshot_length N _, ?_⟩
    intro z hz
    obtain ⟨i, hi, he⟩ := snapshot_mem_below N (encodeTrace r bs) z hz
    exact (qAlphabet_mem L z).mpr (he ▸ hq i hi)
  · apply (finiteWords_mem (digitAlphabet (4*w)) t _).mpr
    refine ⟨?_, ?_⟩
    · change (symbolWord (packCodes (traceCodes bs))).length = t
      simpa only [symbolWord, List.length_map] using ht
    · intro z hz
      change z ∈ (packCodes (traceCodes bs)).map symbolNumber at hz
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hz
      exact (digitAlphabet_mem (4*w) z).mpr (he ▸ packed_alphabet htr w hw p hp)

theorem numericKey_injective_on_bucket (F : DNF) (N L w s t : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (hs : 0 < s) (xs ys : List RowState)
    (hx : xs ∈ bucketUniverse F N L s t) (hy : ys ∈ bucketUniverse F N L s t)
    (he : numericKey F N s xs = numericKey F N s ys) : xs = ys := by
  obtain ⟨hlx, _, hdx, _⟩ := bucket_data F N L s t xs hx
  obtain ⟨hly, _, hdy, _⟩ := bucket_data F N L s t ys hy
  have htx : FixedTail xs.length (realizeRows xs) := realizeRows_tail xs
  have hty : FixedTail ys.length (realizeRows ys) := realizeRows_tail ys
  rw [hlx] at htx
  rw [hly] at hty
  have h1 := congrArg Prod.fst he
  have hwrd : symbolWord (finiteKey N (realizeRows xs) (selectedPrefix F (realizeRows xs) s)).2 =
      symbolWord (finiteKey N (realizeRows ys) (selectedPrefix F (realizeRows ys) s)).2 := congrArg Prod.snd he
  have h2 := symbolWord_injective _ _ hwrd
  have hk : finiteKey N (realizeRows xs) (selectedPrefix F (realizeRows xs) s) =
      finiteKey N (realizeRows ys) (selectedPrefix F (realizeRows ys) s) := Prod.ext h1 h2
  have hr := selectedKey_injective N w s hn hw hs hdx hdy htx hty hk
  have hsx := snapshot_realizeRows xs
  have hsy := snapshot_realizeRows ys
  rw [hlx, hr, ← hly] at hsx
  exact hsx.symm.trans hsy

theorem bucket_pointwise (F : DNF) (a q L N w s t : Nat) (hn : Normalized F)
    (hw : WidthBound F w) (hs : 0 < s) (hmarg : q*L ≤ 2*fixedQ a q L)
    (xs : List RowState) (hx : xs ∈ bucketUniverse F N L s t) :
    q^t * (fixedQ a q L)^N * wordWeight (rowP a q L) xs ≤
      (2*a)^t * (fixedP a q L)^N * wordWeight (rowQ a q L) (numericKey F N s xs).1 := by
  obtain ⟨hl, _, hd, ht⟩ := bucket_data F N L s t xs hx
  have htail : FixedTail xs.length (realizeRows xs) := realizeRows_tail xs
  rw [hl] at htail
  have h := (selected_transport F (realizeRows xs) N a q L w s hn hw hs hd htail hmarg).2.2
  have hsrc : wordWeight (rowP a q L) xs = productRows (rowP a q L) (realizeRows xs) N := by
    rw [← hl, ← snapshot_weight, snapshot_realizeRows]
  change q^(packCodes (traceCodes (selectedPrefix F (realizeRows xs) s))).length *
    (fixedQ a q L)^N * productRows (rowP a q L) (realizeRows xs) N ≤
      (2*a)^(packCodes (traceCodes (selectedPrefix F (realizeRows xs) s))).length *
        (fixedP a q L)^N * productRows (rowQ a q L)
          (encodeTrace (realizeRows xs) (selectedPrefix F (realizeRows xs) s)) N at h
  rw [ht] at h
  rw [hsrc]
  simpa only [numericKey, finiteKey, snapshot_weight] using h

theorem power_product (x y : Nat) : ∀ n, (x*y)^n = x^n*y^n
  | 0 => rfl
  | n+1 => by
    simp only [Nat.pow_succ, power_product x y n, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Main finite summed estimate. No image multiplicity, weight-sum, or
code-count hypothesis: all of those are derived in this module. -/
theorem bucket_mass_bound (F : DNF) (a q L N w s t : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (hs : 0 < s)
    (ha : a ≤ q) (hq : q ≤ fixedP a q L) (hmarg : q*L ≤ 2*fixedQ a q L) :
    q^t * (fixedQ a q L)^N * bucketMass F a q L N s t ≤
      (8*a*w)^t * (fixedP a q L)^N * (rowDenominator q L)^N := by
  have h := massSum_injective_transport (numericKey F N s)
    (fun xs => q^t * (fixedQ a q L)^N * wordWeight (rowP a q L) xs)
    (fun k => (2*a)^t * (fixedP a q L)^N * wordWeight (rowQ a q L) k.1)
    (bucketUniverse F N L s t) (keyUniverse N L w t) (bucket_nodup F N L s t)
    (fun xs hx => numericKey_support F N L w s t xs hn hw hs hx)
    (fun xs ys hx hy he => numericKey_injective_on_bucket F N L w s t hn hw hs xs ys hx hy he)
    (fun xs hx => bucket_pointwise F a q L N w s t hn hw hs hmarg xs hx)
  rw [massSum_scale (wordWeight (rowP a q L)) (q^t * (fixedQ a q L)^N),
    massSum_scale (fun k : List RowState × List Nat => wordWeight (rowQ a q L) k.1)
      ((2*a)^t * (fixedP a q L)^N), keyUniverse_weight a q L N w t ha hq] at h
  unfold bucketMass
  calc
    _ ≤ (2*a)^t * (fixedP a q L)^N * ((4*w)^t * (rowDenominator q L)^N) := h
    _ = ((2*a)^t * (4*w)^t) * (fixedP a q L)^N * (rowDenominator q L)^N := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = (8*a*w)^t * (fixedP a q L)^N * (rowDenominator q L)^N := by
      rw [← power_product (2*a) (4*w) t]
      have he : (2*a)*(4*w) = 8*a*w := by
        calc
          (2*a)*(4*w) = (2*4)*a*w := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 8*a*w := rfl
      rw [he]

/-! Finite geometric identity. No real exponentials or rational divisions. -/
def geometricScaled (q c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => q^n + c * geometricScaled q c n

theorem geometric_identity (q c g : Nat) (h : g + c = q) : ∀ n,
    g * geometricScaled q c n + c^n = q^n
  | 0 => by simp [geometricScaled]
  | n + 1 => by
    calc
      g * geometricScaled q c (n+1) + c^(n+1) =
          g*q^n + c*(g*geometricScaled q c n + c^n) := by
        simp only [geometricScaled, Nat.pow_succ, Nat.mul_add,
          Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc]
      _ = g*q^n + c*q^n := by rw [geometric_identity q c g h n]
      _ = q^(n+1) := by rw [← Nat.add_mul, h, Nat.pow_succ, Nat.mul_comm]

theorem geometric_bound (q c : Nat) (hc : c ≤ q) (n : Nat) :
    (q-c) * geometricScaled q c n ≤ q^n := by
  have h := geometric_identity q c (q-c) (Nat.sub_add_cancel hc) n
  omega

/-! Exhaustive partition of bad restrictions by selected code length. -/
def rangeSum (M : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rangeSum M s n + M (s+n)

theorem rangeSum_add (M V : Nat → Nat) (s : Nat) : ∀ n,
    rangeSum (fun t => M t + V t) s n = rangeSum M s n + rangeSum V s n
  | 0 => rfl
  | n+1 => by
    simp only [rangeSum, rangeSum_add M V s n]
    omega

theorem rangeSum_zero (s : Nat) : ∀ n, rangeSum (fun _ => 0) s n = 0
  | 0 => rfl
  | n+1 => by simp only [rangeSum, rangeSum_zero s n, Nat.add_zero]

theorem rangeSum_delta (j v s : Nat) : ∀ n,
    rangeSum (fun t => if t = j then v else 0) s n =
      if s ≤ j ∧ j < s+n then v else 0
  | 0 => by
    have h : ¬ (s ≤ j ∧ j < s+0) := fun h => Nat.not_lt_of_ge h.1 h.2
    exact (ite_eq_right h).symm
  | n+1 => by
    change rangeSum (fun t => if t = j then v else 0) s n +
      (if s+n = j then v else 0) = (if s ≤ j ∧ j < s+(n+1) then v else 0)
    refine (congrArg (fun k => k + (if s+n = j then v else 0))
      (rangeSum_delta j v s n)).trans ?_
    have hsuc : s+(n+1) = (s+n).succ := Nat.add_succ s n
    cases (instDecidableEqNat (s+n) j) with
    | isTrue he =>
      have h0 : ¬ (s ≤ j ∧ j < s+n) := fun h => Nat.ne_of_lt h.2 he.symm
      have h1 : s ≤ j ∧ j < s+(n+1) :=
        ⟨he ▸ Nat.le_add_right s n, hsuc.symm ▸ (he ▸ Nat.lt_succ_self (s+n))⟩
      exact (congr (congrArg Nat.add (ite_eq_right h0)) (ite_eq_left he)).trans
        ((Nat.zero_add v).trans (ite_eq_left h1).symm)
    | isFalse he =>
      cases (instDecidableAnd (p := s ≤ j) (q := j < s+n)) with
      | isTrue h0 =>
        have h1 : s ≤ j ∧ j < s+(n+1) :=
          ⟨h0.1, hsuc.symm ▸ Nat.lt_succ_of_lt h0.2⟩
        exact (congr (congrArg Nat.add (ite_eq_left h0)) (ite_eq_right he)).trans
          ((Nat.add_zero v).trans (ite_eq_left h1).symm)
      | isFalse h0 =>
        have h1 : ¬ (s ≤ j ∧ j < s+(n+1)) := fun h =>
          h0 ⟨h.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Eq.mp (congrArg (fun b => j < b) hsuc) h.2)) (Ne.symm he)⟩
        exact (congr (congrArg Nat.add (ite_eq_right h0)) (ite_eq_right he)).trans
          ((Nat.zero_add 0).trans (ite_eq_right h1).symm)

theorem rangeSum_massSum {α : Type} (W : Nat → α → Nat) (s n : Nat) : ∀ xs : List α,
    rangeSum (fun t => massSum (W t) xs) s n =
      massSum (fun x => rangeSum (fun t => W t x) s n) xs
  | [] => rangeSum_zero s n
  | x :: xs => by
    change rangeSum (fun t => W t x + massSum (W t) xs) s n = _
    rw [rangeSum_add, rangeSum_massSum W s n xs] <;> rfl

theorem keepItems_weight {α : Type} (test : α → Bool) (W : α → Nat) : ∀ xs : List α,
    massSum W (keepItems test xs) = massSum (fun x => if test x then W x else 0) xs
  | [] => rfl
  | x :: xs => by
    cases h : test x with
    | false => simp only [keepItems, h, Bool.false_eq_true, reduceIte,
        massSum, Nat.zero_add, keepItems_weight test W xs]
    | true => simp only [keepItems, h, reduceIte, massSum, keepItems_weight test W xs]

def badWeight (F : DNF) (s : Nat) (W : List RowState → Nat) (xs : List RowState) : Nat :=
  if s ≤ cdtDepth (canonicalCDT F (realizeRows xs)) then W xs else 0

def badMass (F : DNF) (a q L N s : Nat) : Nat :=
  massSum (badWeight F s (wordWeight (rowP a q L))) (finiteWords (pAlphabet L) N)

theorem bucket_partition_point (F : DNF) (w s : Nat) (W : List RowState → Nat)
    (hn : Normalized F) (hw : WidthBound F w) (hs : 0 < s) (xs : List RowState) :
    rangeSum (fun t => if inBucket F s t xs then W xs else 0) s w = badWeight F s W xs := by
  let r := realizeRows xs
  let j := (packCodes (traceCodes (selectedPrefix F r s))).length
  by_cases hd : s ≤ cdtDepth (canonicalCDT F r)
  · obtain ⟨_, hlo, hhi⟩ := selectedPrefix_spec F r w s hn hw hs hd
    have hspan : s ≤ j ∧ j < s+w := by
      dsimp only [j]
      rw [packed_cost]
      exact ⟨hlo, hhi⟩
    have he : (fun t => if inBucket F s t xs then W xs else 0) =
        (fun t => if t = j then W xs else 0) := by
      funext t
      by_cases ht : t = j
      · subst t
        have hb : inBucket F s j xs = true := by
          change decide (s ≤ cdtDepth (canonicalCDT F r) ∧ j = j) = true
          exact decide_eq_true ⟨hd, rfl⟩
        rw [hb, ite_eq_left rfl, ite_eq_left rfl]
      · have hb : inBucket F s t xs = false := by
          cases hh : inBucket F s t xs with
          | false => rfl
          | true =>
            have hc : s ≤ cdtDepth (canonicalCDT F r) ∧ j = t := of_decide_eq_true hh
            exact False.elim (ht hc.2.symm)
        simp only [hb, ht, Bool.false_eq_true, ite_false]
    rw [he, rangeSum_delta j (W xs) s w, ite_eq_left hspan]
    unfold badWeight
    exact (ite_eq_left hd).symm
  · have he : (fun t => if inBucket F s t xs then W xs else 0) = (fun _ => 0) := by
      funext t
      have hb : inBucket F s t xs = false := by
        cases hh : inBucket F s t xs with
        | false => rfl
        | true =>
          have hc : s ≤ cdtDepth (canonicalCDT F r) ∧ j = t := of_decide_eq_true hh
          exact False.elim (hd hc.1)
      simp only [hb, Bool.false_eq_true, reduceIte]
    rw [he, rangeSum_zero]
    unfold badWeight
    exact (ite_eq_right hd).symm

theorem badMass_partition (F : DNF) (a q L N w s : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (hs : 0 < s) :
    rangeSum (bucketMass F a q L N s) s w = badMass F a q L N s := by
  let xs := finiteWords (pAlphabet L) N
  let W := wordWeight (rowP a q L)
  have he : bucketMass F a q L N s = (fun t => massSum (fun z => if inBucket F s t z then W z else 0) xs) := by
    funext t
    exact keepItems_weight (inBucket F s t) W xs
  rw [he, rangeSum_massSum]
  unfold badMass
  exact massSum_congr _ _ xs (fun z _ => bucket_partition_point F w s W hn hw hs z)

/-! Exact finite geometric composition, using the common denominator q^(s+n-1). -/
theorem geometric_right_step (q c : Nat) : ∀ n,
    geometricScaled q c (n+1) = q * geometricScaled q c n + c^n
  | 0 => by simp [geometricScaled]
  | n+1 => by
    calc
      geometricScaled q c (n+1+1) = q^(n+1) + c*geometricScaled q c (n+1) := rfl
      _ = q^(n+1) + c*(q*geometricScaled q c n + c^n) := by rw [geometric_right_step q c n]
      _ = q*geometricScaled q c (n+1) + c^(n+1) := by
        simp only [geometricScaled, Nat.pow_succ, Nat.mul_add,
          Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc]

/-- Sum bounds with different denominator powers after multiplying each by
its missing factor of q. The positive threshold is written k+1. -/
theorem scaled_range_bound (M : Nat → Nat) (q c B C k : Nat)
    (h : ∀ t, q^t * B * M t ≤ c^t * C) : ∀ n,
    q^(k+n) * B * rangeSum M (k+1) n ≤ C*c^(k+1)*geometricScaled q c n
  | 0 => by simp [rangeSum, geometricScaled]
  | n+1 => by
    have hp := Nat.mul_le_mul_left q (scaled_range_bound M q c B C k h n)
    have hl := h (k+1+n)
    have he : k+1+n = k+(n+1) := by omega
    rw [he] at hl
    have hsum := Nat.add_le_add hp hl
    calc
      q^(k+(n+1))*B*rangeSum M (k+1) (n+1) =
          q*(q^(k+n)*B*rangeSum M (k+1) n) + q^(k+(n+1))*B*M (k+1+n) := by
        have hpow : q ^ (k+(n+1)) = q ^ (k+n) * q := by
          rw [← Nat.add_assoc, Nat.pow_succ]
        simp only [rangeSum, Nat.mul_add, hpow]
        ac_rfl
      _ ≤ q*(C*c^(k+1)*geometricScaled q c n) + c^(k+(n+1))*C := by simpa only [he] using hsum
      _ = C*c^(k+1)*geometricScaled q c (n+1) := by
        rw [geometric_right_step, ← he, Nat.pow_add c (k+1) n]
        rw [Nat.mul_add]
        ac_rfl

theorem finite_switching_bound (F : DNF) (a q L N w k : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (ha : a ≤ q)
    (hq : q ≤ fixedP a q L) (hmarg : q*L ≤ 2*fixedQ a q L) :
    q^(k+w) * (fixedQ a q L)^N * badMass F a q L N (k+1) ≤
      ((fixedP a q L)^N * (rowDenominator q L)^N) * (8*a*w)^(k+1) *
        geometricScaled q (8*a*w) w := by
  have h := scaled_range_bound (bucketMass F a q L N (k+1)) q (8*a*w)
    ((fixedQ a q L)^N) ((fixedP a q L)^N * (rowDenominator q L)^N) k
    (fun t => by
      have hb := bucket_mass_bound F a q L N w (k+1) t hn hw (Nat.zero_lt_succ k) ha hq hmarg
      simpa only [Nat.mul_assoc] using hb) w
  rw [badMass_partition F a q L N w (k+1) hn hw (Nat.zero_lt_succ k)] at h
  exact h

/-- Division-free infinite-tail envelope, retaining the common q^w factor.
For q>0, cancellation of that positive factor gives the usual tail bound.
The e^2 estimate for (A/B)^N is intentionally left analytic. -/
theorem switching_tail_scaled (F : DNF) (a q L N w k : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (ha : a ≤ q)
    (hq : q ≤ fixedP a q L) (hmarg : q*L ≤ 2*fixedQ a q L) (hc : 8*a*w ≤ q) :
    q^w * (q^k * (fixedQ a q L)^N * badMass F a q L N (k+1) * (q-8*a*w)) ≤
      q^w * (((fixedP a q L)^N * (rowDenominator q L)^N) * (8*a*w)^(k+1)) := by
  have hf := finite_switching_bound F a q L N w k hn hw ha hq hmarg
  have h1 := Nat.mul_le_mul_left (q-8*a*w) hf
  have h2 := Nat.mul_le_mul_left (((fixedP a q L)^N * (rowDenominator q L)^N) * (8*a*w)^(k+1))
    (geometric_bound q (8*a*w) hc w)
  calc
    _ ≤ ((fixedP a q L)^N * (rowDenominator q L)^N) * (8*a*w)^(k+1) *
          ((q-8*a*w)*geometricScaled q (8*a*w) w) := by
      simpa only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1
    _ ≤ _ := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h2

/-- Cancellation from order and positivity, without introducing a division. -/
theorem cancel_positive_factor (m x y : Nat) (hm : 0 < m) (h : m*x ≤ m*y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have he : y + (x-y) = x := by omega
    have hp : 0 < m*(x-y) := Nat.mul_pos hm (by omega)
    rw [← he, Nat.mul_add] at h
    omega

theorem positive_nat_power (q : Nat) (hq : 0 < q) : ∀ n, 0 < q^n
  | 0 => by simp
  | n+1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (positive_nat_power q hq n) hq

/-- Final rational-probability inequality, with all denominators cleared.
Here s=k+1 and c=8*a*w. Strict c<q is needed for interpretation as a tail
bound. The natural-number inequality has no probability or summation premise. -/
theorem switching_tail_bound (F : DNF) (a q L N w k : Nat)
    (hn : Normalized F) (hw : WidthBound F w) (ha : a ≤ q)
    (hq : q ≤ fixedP a q L) (hmarg : q*L ≤ 2*fixedQ a q L)
    (hqpos : 0 < q) (hc : 8*a*w < q) :
    q^k * (fixedQ a q L)^N * badMass F a q L N (k+1) * (q-8*a*w) ≤
      ((fixedP a q L)^N * (rowDenominator q L)^N) * (8*a*w)^(k+1) :=
  cancel_positive_factor (q^w) _ _ (positive_nat_power q hqpos w)
    (switching_tail_scaled F a q L N w k hn hw ha hq hmarg (Nat.le_of_lt hc))

#print axioms massSum_append
#print axioms massSum_map
#print axioms massSum_scale
#print axioms massSum_const
#print axioms massSum_congr
#print axioms split_at_member
#print axioms mem_without_middle
#print axioms massSum_injective_transport
#print axioms prependWords_mem
#print axioms expandWords_mem
#print axioms finiteWords_mem
#print axioms nodup_append_disjoint
#print axioms prependWords_nodup
#print axioms expandWords_nodup
#print axioms finiteWords_nodup
#print axioms expandWords_weight
#print axioms finiteWords_weight
#print axioms expandWords_length
#print axioms finiteWords_length
#print axioms pAlphabet_mem
#print axioms qAlphabet_mem
#print axioms pAlphabet_nodup
#print axioms qAlphabet_nodup
#print axioms digitAlphabet_mem
#print axioms digitAlphabet_length
#print axioms digitAlphabet_nodup
#print axioms pAlphabet_weight
#print axioms fixedP_add_free
#print axioms pAlphabet_normalized
#print axioms qAlphabet_normalized
#print axioms pUniverse_normalized
#print axioms qUniverse_normalized
#print axioms realizeRows_tail
#print axioms realizeRows_mem
#print axioms snapshot_congr_below
#print axioms snapshot_realizeRows
#print axioms snapshot_mem_below
#print axioms snapshot_weight
#print axioms pairUniverse_mem
#print axioms pairUniverse_weight
#print axioms keyUniverse_weight
#print axioms keepItems_mem
#print axioms keepItems_nodup
#print axioms bucket_data
#print axioms bucket_nodup
#print axioms numericKey_support
#print axioms numericKey_injective_on_bucket
#print axioms bucket_pointwise
#print axioms power_product
#print axioms bucket_mass_bound
#print axioms geometric_identity
#print axioms geometric_bound
#print axioms rangeSum_add
#print axioms rangeSum_zero
#print axioms rangeSum_delta
#print axioms rangeSum_massSum
#print axioms keepItems_weight
#print axioms bucket_partition_point
#print axioms badMass_partition
#print axioms geometric_right_step
#print axioms scaled_range_bound
#print axioms finite_switching_bound
#print axioms switching_tail_scaled
#print axioms cancel_positive_factor
#print axioms positive_nat_power
#print axioms switching_tail_bound

end GlobalSingletonEncoding

/-! G2a: finite adaptive marker counting. Conditioning is by equality-test
transcripts, not by an arbitrary event. Every row has its own remaining
address list; the exact compatible set is their Cartesian product. -/
namespace GlobalSingletonEncoding

abbrev MarkerDomains := List (List Nat)

def markerWorlds : MarkerDomains → List (List Nat)
  | [] => [[]]
  | d :: ds => expandWords d (markerWorlds ds)

def markerCount : MarkerDomains → Nat
  | [] => 1
  | d :: ds => d.length * markerCount ds

def markerFit : MarkerDomains → List Nat → Prop
  | [], [] => True
  | d :: ds, x :: xs => x ∈ d ∧ markerFit ds xs
  | _, _ => False

def markerND : MarkerDomains → Prop
  | [] => True
  | d :: ds => d.Nodup ∧ markerND ds

def markerDomain : MarkerDomains → Nat → List Nat
  | [], _ => []
  | d :: _, 0 => d
  | _ :: ds, r+1 => markerDomain ds r

def markerEq (x a : Nat) : Bool := decide (x = a)

def markerTest (r a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => match r with
    | 0 => markerEq x a
    | j+1 => markerTest j a xs

def markerFilter (a : Nat) (b : Bool) (d : List Nat) : List Nat :=
  keepItems (fun x => decide (markerEq x a = b)) d

def markerCut : MarkerDomains → Nat → Nat → Bool → MarkerDomains
  | [], _, _, _ => []
  | d :: ds, 0, a, b => markerFilter a b d :: ds
  | d :: ds, r+1, a, b => d :: markerCut ds r a b

theorem markerWorlds_length : ∀ ds, (markerWorlds ds).length = markerCount ds
  | [] => rfl
  | d :: ds => by
    simp only [markerWorlds, expandWords_length, markerWorlds_length ds, markerCount]

theorem markerWorlds_mem : ∀ ds xs, xs ∈ markerWorlds ds ↔ markerFit ds xs
  | [], [] => by simp [markerWorlds, markerFit]
  | [], x :: xs => by simp [markerWorlds, markerFit]
  | d :: ds, [] => by
    constructor
    · intro h
      obtain ⟨a, ys, _, _, he⟩ := (expandWords_mem d (markerWorlds ds) []).mp h
      cases he
    · intro h; exact False.elim h
  | d :: ds, x :: xs => by
    constructor
    · intro h
      obtain ⟨a, ys, ha, hy, he⟩ := (expandWords_mem d (markerWorlds ds) (x::xs)).mp h
      have hh := List.cons.inj he
      have hx : x ∈ d := by rw [hh.1]; exact ha
      have hxs : xs ∈ markerWorlds ds := by rw [hh.2]; exact hy
      exact ⟨hx, (markerWorlds_mem ds xs).mp hxs⟩
    · intro h
      exact (expandWords_mem d (markerWorlds ds) (x::xs)).mpr
        ⟨x, xs, h.1, (markerWorlds_mem ds xs).mpr h.2, rfl⟩

theorem markerWorlds_nodup : ∀ ds, markerND ds → (markerWorlds ds).Nodup
  | [], _ => by simp [markerWorlds]
  | d :: ds, h => expandWords_nodup d _ h.1 (markerWorlds_nodup ds h.2)

theorem markerFilter_mem (a : Nat) (b : Bool) (d : List Nat) (x : Nat) :
    x ∈ markerFilter a b d ↔ x ∈ d ∧ markerEq x a = b := by
  unfold markerFilter
  constructor
  · intro h
    have hh := (keepItems_mem (fun y => decide (markerEq y a = b)) d x).mp h
    exact ⟨hh.1, of_decide_eq_true hh.2⟩
  · intro h
    exact (keepItems_mem (fun y => decide (markerEq y a = b)) d x).mpr
      ⟨h.1, decide_eq_true h.2⟩

theorem markerCut_nd : ∀ ds r a b, markerND ds → markerND (markerCut ds r a b)
  | [], _, _, _, _ => trivial
  | d :: _ds, 0, _a, _b, h => ⟨keepItems_nodup _ d h.1, h.2⟩
  | _d :: ds, r+1, a, b, h => ⟨h.1, markerCut_nd ds r a b h.2⟩

theorem markerCut_length : ∀ ds r a b, (markerCut ds r a b).length = ds.length
  | [], _, _, _ => rfl
  | d :: ds, 0, _, _ => rfl
  | d :: ds, r+1, a, b => by
    simp only [markerCut, List.length_cons, markerCut_length ds r a b]

theorem markerCut_fit : ∀ ds xs r a b, r < ds.length →
    (markerFit (markerCut ds r a b) xs ↔ markerFit ds xs ∧ markerTest r a xs = b)
  | [], _, r, _, _, h => by simp at h
  | d :: ds, [], 0, _, _, _ => by
    constructor
    · intro h; exact False.elim h
    · intro h; exact False.elim h.1
  | d :: ds, [], r+1, _, _, _ => by
    constructor
    · intro h; exact False.elim h
    · intro h; exact False.elim h.1
  | d :: ds, x :: xs, 0, a, b, _ => by
    change ((x ∈ markerFilter a b d ∧ markerFit ds xs) ↔
      (x ∈ d ∧ markerFit ds xs) ∧ markerEq x a = b)
    rw [markerFilter_mem]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  | d :: ds, x :: xs, r+1, a, b, h => by
    have hr : r < ds.length := by simp only [List.length_cons] at h; omega
    change (x ∈ d ∧ markerFit (markerCut ds r a b) xs) ↔
      (x ∈ d ∧ markerFit ds xs) ∧ markerTest r a xs = b
    rw [markerCut_fit ds xs r a b hr]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩, fun h => ⟨h.1.1,⟨h.1.2,h.2⟩⟩⟩

theorem markerCut_worlds (ds : MarkerDomains) (xs : List Nat) (r a : Nat) (b : Bool)
    (hr : r < ds.length) :
    xs ∈ markerWorlds (markerCut ds r a b) ↔
      xs ∈ markerWorlds ds ∧ markerTest r a xs = b := by
  simpa only [markerWorlds_mem] using markerCut_fit ds xs r a b hr

/-! The product is exact even after a transcript of adaptively selected tests. -/
structure MarkerObservation where
  row : Nat
  addr : Nat
  hit : Bool

def markerHistory : MarkerDomains → List MarkerObservation → MarkerDomains
  | ds, [] => ds
  | ds, o :: os => markerHistory (markerCut ds o.row o.addr o.hit) os

def markerHistoryOK (n : Nat) : List MarkerObservation → Prop
  | [] => True
  | o :: os => o.row < n ∧ markerHistoryOK n os

def markerConsistent (xs : List Nat) : List MarkerObservation → Prop
  | [] => True
  | o :: os => markerTest o.row o.addr xs = o.hit ∧ markerConsistent xs os

theorem markerHistory_nd : ∀ os ds, markerND ds → markerND (markerHistory ds os)
  | [], _, h => h
  | o :: os, ds, h => markerHistory_nd os _ (markerCut_nd ds o.row o.addr o.hit h)

theorem markerHistory_length : ∀ os ds, (markerHistory ds os).length = ds.length
  | [], _ => rfl
  | o :: os, ds => by
    simp only [markerHistory, markerHistory_length os, markerCut_length]

theorem markerHistory_worlds : ∀ os ds xs, markerHistoryOK ds.length os →
    (xs ∈ markerWorlds (markerHistory ds os) ↔ xs ∈ markerWorlds ds ∧ markerConsistent xs os)
  | [], ds, xs, _ => by
    exact ⟨fun h => ⟨h,True.intro⟩, fun h => h.1⟩
  | o :: os, ds, xs, h => by
    have hrest : markerHistoryOK (markerCut ds o.row o.addr o.hit).length os := by
      rw [markerCut_length]; exact h.2
    change xs ∈ markerWorlds (markerHistory (markerCut ds o.row o.addr o.hit) os) ↔ _
    rw [markerHistory_worlds os _ xs hrest, markerCut_worlds ds xs o.row o.addr o.hit h.1]
    exact ⟨fun h => ⟨h.1.1,⟨h.1.2,h.2⟩⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

/-! Exact finite conditional masses, not conditional probabilities as premises. -/
theorem marker_same_mass (W : List Nat → Nat) (xs ys : List (List Nat))
    (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ x, x ∈ xs ↔ x ∈ ys) :
    massSum W xs = massSum W ys := by
  apply Nat.le_antisymm
  · exact massSum_injective_transport (fun x => x) W W xs ys hx
      (fun x h => (hm x).mp h) (fun _ _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  · exact massSum_injective_transport (fun x => x) W W ys xs hy
      (fun x h => (hm x).mpr h) (fun _ _ _ _ h => h) (fun _ _ => Nat.le_refl _)

theorem marker_cut_mass (ds : MarkerDomains) (r a : Nat) (b : Bool)
    (hn : markerND ds) (hr : r < ds.length) (W : List Nat → Nat) :
    massSum W (markerWorlds (markerCut ds r a b)) =
      massSum (fun x => if markerTest r a x = b then W x else 0) (markerWorlds ds) := by
  let f : List Nat → Bool := fun x => decide (markerTest r a x = b)
  have he := marker_same_mass W (markerWorlds (markerCut ds r a b))
    (keepItems f (markerWorlds ds)) (markerWorlds_nodup _ (markerCut_nd ds r a b hn))
    (keepItems_nodup f _ (markerWorlds_nodup ds hn)) (fun x => by
      rw [markerCut_worlds ds x r a b hr, keepItems_mem]
      exact ⟨fun h => ⟨h.1, decide_eq_true h.2⟩, fun h => ⟨h.1, of_decide_eq_true h.2⟩⟩)
  rw [he, keepItems_weight]
  apply massSum_congr
  intro x hx
  by_cases hb : markerTest r a x = b
  · have hf : f x = true := decide_eq_true hb
    simp only [hf, reduceIte, ite_eq_left hb]
  · have hf : f x = false := by
      cases hh : f x with
      | false => rfl
      | true => exact False.elim (hb (of_decide_eq_true hh))
    simp only [hf, Bool.false_eq_true, reduceIte, ite_eq_right hb]

theorem marker_filter_partition (a : Nat) : ∀ xs : List Nat,
    (markerFilter a true xs).length + (markerFilter a false xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := marker_filter_partition a xs
    cases h : markerEq x a with
    | false =>
      have ht : decide (markerEq x a = true) = false := by
        cases hh : decide (markerEq x a = true) with
        | false => rfl
        | true => have he := of_decide_eq_true hh; rw [h] at he; cases he
      have hf : decide (markerEq x a = false) = true := decide_eq_true h
      change (keepItems (fun y => decide (markerEq y a = true)) (x::xs)).length +
        (keepItems (fun y => decide (markerEq y a = false)) (x::xs)).length = (x::xs).length
      simp only [keepItems, ht, hf, Bool.false_eq_true, reduceIte, List.length_cons]
      change (markerFilter a true xs).length + ((markerFilter a false xs).length+1) = xs.length+1
      omega
    | true =>
      have ht : decide (markerEq x a = true) = true := decide_eq_true h
      have hf : decide (markerEq x a = false) = false := by
        cases hh : decide (markerEq x a = false) with
        | false => rfl
        | true => have he := of_decide_eq_true hh; rw [h] at he; cases he
      change (keepItems (fun y => decide (markerEq y a = true)) (x::xs)).length +
        (keepItems (fun y => decide (markerEq y a = false)) (x::xs)).length = (x::xs).length
      simp only [keepItems, ht, hf, Bool.false_eq_true, reduceIte, List.length_cons]
      change ((markerFilter a true xs).length+1) + (markerFilter a false xs).length = xs.length+1
      omega

theorem marker_count_partition : ∀ ds r a, r < ds.length →
    markerCount (markerCut ds r a true) + markerCount (markerCut ds r a false) = markerCount ds
  | [], r, a, hr => by simp at hr
  | d :: ds, 0, a, _ => by
    change (markerFilter a true d).length * markerCount ds +
      (markerFilter a false d).length * markerCount ds = d.length * markerCount ds
    rw [← Nat.add_mul, marker_filter_partition a d]
  | d :: ds, r+1, a, hr => by
    have h : r < ds.length := by simp only [List.length_cons] at hr; omega
    simp only [markerCut, markerCount, ← Nat.mul_add, marker_count_partition ds r a h]

theorem markerDomain_nd : ∀ ds r, markerND ds → (markerDomain ds r).Nodup
  | [], _, _ => by simp [markerDomain]
  | d :: ds, 0, h => h.1
  | d :: ds, r+1, h => markerDomain_nd ds r h.2

theorem marker_hit_list_short (a : Nat) (d : List Nat) (hn : d.Nodup) :
    (markerFilter a true d).length ≤ 1 := by
  have hnd : (markerFilter a true d).Nodup :=
    keepItems_nodup (fun x => decide (markerEq x a = true)) d hn
  have he : ∀ x, x ∈ markerFilter a true d → x = a :=
    fun x h => of_decide_eq_true ((markerFilter_mem a true d x).mp h).2
  cases h : markerFilter a true d with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hx : x = a := he x (h.symm ▸ List.Mem.head (y::ys))
      have hy : y = a := he y (h.symm ▸ List.mem_cons_of_mem x (List.Mem.head ys))
      have hn' : (x :: y :: ys).Nodup := by
        rw [← h]
        exact hnd
      have hxy : x = y := hx.trans hy.symm
      have hm : x ∈ y :: ys := by
        rw [hxy]
        exact List.Mem.head ys
      exact False.elim ((List.nodup_cons.mp hn').1 hm)

theorem marker_hit_scaled : ∀ ds r a K, markerND ds → r < ds.length →
    K ≤ (markerDomain ds r).length →
    K * markerCount (markerCut ds r a true) ≤ markerCount ds
  | [], r, a, K, hn, hr, _ => by simp at hr
  | d :: ds, 0, a, K, hn, _, hK => by
    have hm := Nat.mul_le_mul hK (marker_hit_list_short a d hn.1)
    have hle : K * (markerFilter a true d).length ≤ d.length := by
      simpa only [Nat.mul_one, markerDomain] using hm
    change K * ((markerFilter a true d).length * markerCount ds) ≤ d.length * markerCount ds
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hle
  | d :: ds, r+1, a, K, hn, hr, hK => by
    have h : r < ds.length := by simp only [List.length_cons] at hr; omega
    have hi := marker_hit_scaled ds r a K hn.2 h hK
    change K * (d.length * markerCount (markerCut ds r a true)) ≤ d.length * markerCount ds
    simpa only [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using Nat.mul_le_mul_left d.length hi

/-! An unseen row loses at most one address per failed observation. -/
theorem markerCut_domain_other : ∀ ds r j a b, r ≠ j →
    markerDomain (markerCut ds j a b) r = markerDomain ds r
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, _, h => False.elim (h rfl)
  | _ :: _, 0, _j+1, _, _, _ => rfl
  | _ :: _, _r+1, 0, _, _, _ => rfl
  | _ :: ds, r+1, j+1, a, b, h =>
    markerCut_domain_other ds r j a b (fun he => h (congrArg Nat.succ he))

theorem markerCut_domain_self : ∀ ds r a b, r < ds.length →
    markerDomain (markerCut ds r a b) r = markerFilter a b (markerDomain ds r)
  | [], r, a, b, h => by simp at h
  | d :: ds, 0, _, _, _ => rfl
  | d :: ds, r+1, a, b, h => by
    apply markerCut_domain_self ds r a b
    simp only [List.length_cons] at h; omega

theorem marker_miss_list_bound (a : Nat) (d : List Nat) (hn : d.Nodup) :
    d.length ≤ (markerFilter a false d).length + 1 := by
  have h := marker_filter_partition a d
  have hh := marker_hit_list_short a d hn
  omega

def markerUnhit (r : Nat) : List MarkerObservation → Prop
  | [] => True
  | o :: os => (o.row = r → o.hit = false) ∧ markerUnhit r os

theorem marker_unhit_history_bound : ∀ os ds r, markerND ds → r < ds.length →
    markerHistoryOK ds.length os → markerUnhit r os →
    (markerDomain ds r).length ≤ (markerDomain (markerHistory ds os) r).length + os.length
  | [], ds, r, _, _, _, _ => by simp [markerHistory]
  | o :: os, ds, r, hn, hr, hok, hu => by
    have hd : (markerDomain ds r).length ≤ (markerDomain (markerCut ds o.row o.addr o.hit) r).length + 1 := by
      by_cases he : o.row = r
      · have hb := hu.1 he
        rw [he, hb, markerCut_domain_self ds r o.addr false hr]
        exact marker_miss_list_bound o.addr _ (markerDomain_nd ds r hn)
      · rw [markerCut_domain_other ds r o.row o.addr o.hit (fun h => he h.symm)]
        omega
    have hc := markerCut_nd ds o.row o.addr o.hit hn
    have hl := markerCut_length ds o.row o.addr o.hit
    have hi := marker_unhit_history_bound os (markerCut ds o.row o.addr o.hit) r hc
      (by rw [hl]; exact hr) (by rw [hl]; exact hok.2) hu.2
    simp only [markerHistory, List.length_cons]
    omega

/-! Deterministic adaptive equality-query trees. A hit consumes one round;
a miss consumes one check in the same round. Successful leaves require all
rounds completed. All queried rows must satisfy the local candidate floor. -/
inductive MarkerPlan where
  | leaf (ok : Bool)
  | probe (row addr : Nat) (yes no : MarkerPlan)

def markerAccept : MarkerPlan → List Nat → Bool
  | .leaf b, _ => b
  | .probe r a yes no, xs => if markerTest r a xs then markerAccept yes xs else markerAccept no xs

def markerWins (ds : MarkerDomains) (P : MarkerPlan) : Nat :=
  massSum (fun xs => if markerAccept P xs then 1 else 0) (markerWorlds ds)

def markerPolicy (K w : Nat) (ds : MarkerDomains) (s c : Nat) : MarkerPlan → Prop
  | .leaf b => b = true → s = 0
  | .probe r a yes no => ∃ j k, s = j+1 ∧ c = k+1 ∧ r < ds.length ∧
      K ≤ (markerDomain ds r).length ∧
      markerPolicy K w (markerCut ds r a true) j w yes ∧
      markerPolicy K w (markerCut ds r a false) (j+1) k no

def markerBudget (w : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | j+1, c => c * w^j

theorem marker_budget_full (w : Nat) : ∀ s, markerBudget w s w = w^s
  | 0 => rfl
  | j+1 => by simp only [markerBudget, Nat.pow_succ, Nat.mul_comm]

theorem marker_mass_add (U V : List Nat → Nat) : ∀ xs,
    massSum (fun x => U x + V x) xs = massSum U xs + massSum V xs
  | [] => rfl
  | x :: xs => by simp only [massSum, marker_mass_add U V xs, Nat.add_left_comm, Nat.add_comm]

theorem marker_wins_probe (ds : MarkerDomains) (r a : Nat) (yes no : MarkerPlan)
    (hn : markerND ds) (hr : r < ds.length) :
    markerWins ds (.probe r a yes no) = markerWins (markerCut ds r a true) yes +
      markerWins (markerCut ds r a false) no := by
  unfold markerWins
  rw [marker_cut_mass ds r a true hn hr, marker_cut_mass ds r a false hn hr, ← marker_mass_add]
  apply massSum_congr
  intro x hx
  cases h : markerTest r a x <;> simp [markerAccept, h]

theorem marker_leaf_true (ds : MarkerDomains) : markerWins ds (.leaf true) = markerCount ds := by
  unfold markerWins
  change massSum (fun _ : List Nat => 1) (markerWorlds ds) = markerCount ds
  rw [massSum_const, Nat.one_mul, markerWorlds_length]

theorem marker_leaf_false (ds : MarkerDomains) : markerWins ds (.leaf false) = 0 := by
  unfold markerWins
  change massSum (fun _ : List Nat => 0) (markerWorlds ds) = 0
  rw [massSum_const, Nat.zero_mul]

theorem marker_round_bound (K w : Nat) (P : MarkerPlan) : ∀ ds s c,
    markerND ds → markerPolicy K w ds s c P →
    K^s * markerWins ds P ≤ markerBudget w s c * markerCount ds := by
  induction P with
  | leaf ok =>
    intro ds s c hn hp
    cases ok with
    | false => rw [marker_leaf_false, Nat.mul_zero]; exact Nat.zero_le _
    | true =>
      have hs : s = 0 := hp rfl
      subst s
      rw [marker_leaf_true]
      simp [markerBudget]
  | probe r a yes no ihy ihn =>
    intro ds s c hn hp
    change ∃ j k, s = j+1 ∧ c = k+1 ∧ r < ds.length ∧
      K ≤ (markerDomain ds r).length ∧
      markerPolicy K w (markerCut ds r a true) j w yes ∧
      markerPolicy K w (markerCut ds r a false) (j+1) k no at hp
    obtain ⟨j,k,rfl,rfl,hr,hK,hy,hm⟩ := hp
    let dy := markerCut ds r a true
    let dn := markerCut ds r a false
    have hyb := ihy dy j w (markerCut_nd ds r a true hn) hy
    rw [marker_budget_full] at hyb
    have hnb := ihn dn (j+1) k (markerCut_nd ds r a false hn) hm
    have hhit : K * markerCount dy ≤ markerCount ds := marker_hit_scaled ds r a K hn hr hK
    have hpart : markerCount dy + markerCount dn = markerCount ds := marker_count_partition ds r a hr
    have hmiss : markerCount dn ≤ markerCount ds := by omega
    have hyes : K^(j+1) * markerWins dy yes ≤ w^j * markerCount ds := by
      calc
        K^(j+1) * markerWins dy yes = K * (K^j * markerWins dy yes) := by
          simp only [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ K * (w^j * markerCount dy) := Nat.mul_le_mul_left K hyb
        _ = w^j * (K * markerCount dy) := Nat.mul_left_comm _ _ _
        _ ≤ w^j * markerCount ds := Nat.mul_le_mul_left _ hhit
    have hno : K^(j+1) * markerWins dn no ≤ (k*w^j) * markerCount ds :=
      Nat.le_trans hnb (Nat.mul_le_mul_left _ hmiss)
    rw [marker_wins_probe ds r a yes no hn hr]
    change K^(j+1) * (markerWins dy yes + markerWins dn no) ≤ ((k+1)*w^j) * markerCount ds
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

theorem marker_adaptive_rounds (K w : Nat) (P : MarkerPlan) (ds : MarkerDomains) (s : Nat)
    (hn : markerND ds) (hp : markerPolicy K w ds s w P) :
    K^s * markerWins ds P ≤ w^s * markerCount ds := by
  have h := marker_round_bound K w P ds s w hn hp
  rw [marker_budget_full] at h
  exact h

/-! Replay lemma: for a fixed deterministic plan, the conditional set of
worlds producing a transcript is exactly the compatible product. -/
def markerTrace : MarkerPlan → List Nat → List MarkerObservation
  | .leaf _, _ => []
  | .probe r a yes no, xs =>
    if markerTest r a xs then ⟨r,a,true⟩ :: markerTrace yes xs
    else ⟨r,a,false⟩ :: markerTrace no xs

theorem marker_trace_consistent (P : MarkerPlan) (xs : List Nat) :
    markerConsistent xs (markerTrace P xs) := by
  induction P with
  | leaf b => trivial
  | probe r a yes no ihy ihn =>
    cases h : markerTest r a xs with
    | false =>
      simpa only [markerTrace, h, Bool.false_eq_true, reduceIte, markerConsistent] using
        (And.intro h ihn)
    | true =>
      simpa only [markerTrace, h, reduceIte, markerConsistent] using
        (And.intro h ihy)

theorem marker_trace_replay (P : MarkerPlan) (sample xs : List Nat)
    (h : markerConsistent xs (markerTrace P sample)) : markerTrace P xs = markerTrace P sample := by
  induction P with
  | leaf b => rfl
  | probe r a yes no ihy ihn =>
    cases htest : markerTest r a sample with
    | false =>
      simp only [markerTrace, htest, Bool.false_eq_true, reduceIte, markerConsistent] at h
      simp only [markerTrace, htest, h.1, Bool.false_eq_true, reduceIte, ihn h.2]
    | true =>
      simp only [markerTrace, htest, reduceIte, markerConsistent] at h
      simp only [markerTrace, htest, h.1, reduceIte, ihy h.2]

theorem marker_trace_product (P : MarkerPlan) (ds : MarkerDomains) (sample xs : List Nat)
    (hok : markerHistoryOK ds.length (markerTrace P sample)) :
    xs ∈ markerWorlds (markerHistory ds (markerTrace P sample)) ↔
      xs ∈ markerWorlds ds ∧ markerTrace P xs = markerTrace P sample := by
  rw [markerHistory_worlds _ _ _ hok]
  exact ⟨fun h => ⟨h.1, marker_trace_replay P sample xs h.2⟩, fun h =>
    ⟨h.1, h.2 ▸ marker_trace_consistent P xs⟩⟩

/-! Supply the local floor from the initial product and the global number
of checks. This policy has no per-node conditional probability premise. -/
theorem marker_history_append : ∀ os ts ds,
    markerHistory ds (os ++ ts) = markerHistory (markerHistory ds os) ts
  | [], ts, ds => rfl
  | o :: os, ts, ds => by
    exact marker_history_append os ts (markerCut ds o.row o.addr o.hit)

theorem marker_history_ok_snoc (n : Nat) (o : MarkerObservation) : ∀ os,
    markerHistoryOK n os → o.row < n → markerHistoryOK n (os ++ [o])
  | [], _, hr => ⟨hr,True.intro⟩
  | _ :: ps, hok, hr => ⟨hok.1, marker_history_ok_snoc n o ps hok.2 hr⟩

def markerFuel (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, c => j*w+c

theorem marker_fuel_full (w : Nat) : ∀ s, markerFuel w s w = s*w
  | 0 => by simp [markerFuel]
  | j+1 => by simp only [markerFuel, Nat.succ_mul]

def markerHistoryPolicy (n w : Nat) (os : List MarkerObservation) (s c : Nat) : MarkerPlan → Prop
  | .leaf b => b = true → s = 0
  | .probe r a yes no => ∃ j k, s = j+1 ∧ c = k+1 ∧ r < n ∧ markerUnhit r os ∧
      markerHistoryPolicy n w (os ++ [⟨r,a,true⟩]) j w yes ∧
      markerHistoryPolicy n w (os ++ [⟨r,a,false⟩]) (j+1) k no

theorem marker_policy_from_history (D : MarkerDomains) (L T w : Nat) (P : MarkerPlan)
    (hn : markerND D) (hL : ∀ r, r < D.length → L ≤ (markerDomain D r).length) :
    ∀ os s c, markerHistoryOK D.length os → os.length + markerFuel w s c ≤ T →
    markerHistoryPolicy D.length w os s c P →
      markerPolicy (L-T) w (markerHistory D os) s c P := by
  induction P with
  | leaf ok =>
    intro os s c hvalid hbudget hp
    exact hp
  | probe r a yes no ihy ihn =>
    intro os s c hvalid hbudget hp
    change ∃ j k, s = j+1 ∧ c = k+1 ∧ r < D.length ∧ markerUnhit r os ∧
      markerHistoryPolicy D.length w (os ++ [⟨r,a,true⟩]) j w yes ∧
      markerHistoryPolicy D.length w (os ++ [⟨r,a,false⟩]) (j+1) k no at hp
    obtain ⟨j,k,rfl,rfl,hr,hu,hy,hm⟩ := hp
    have hb := marker_unhit_history_bound os D r hn hr hvalid hu
    have hl := hL r hr
    have hlength := markerHistory_length os D
    have hk : L-T ≤ (markerDomain (markerHistory D os) r).length := by
      simp only [markerFuel] at hbudget
      omega
    have hby : (os ++ [(⟨r,a,true⟩ : MarkerObservation)]).length + markerFuel w j w ≤ T := by
      simp only [List.length_append, List.length_cons, List.length_nil, marker_fuel_full]
      simp only [markerFuel] at hbudget
      omega
    have hbn : (os ++ [(⟨r,a,false⟩ : MarkerObservation)]).length + markerFuel w (j+1) k ≤ T := by
      simp only [List.length_append, List.length_cons, List.length_nil, markerFuel]
      simp only [markerFuel] at hbudget
      omega
    have hey := ihy (os ++ [⟨r,a,true⟩]) j w
      (marker_history_ok_snoc D.length ⟨r,a,true⟩ os hvalid hr) hby hy
    have hen := ihn (os ++ [⟨r,a,false⟩]) (j+1) k
      (marker_history_ok_snoc D.length ⟨r,a,false⟩ os hvalid hr) hbn hm
    rw [marker_history_append] at hey hen
    change markerPolicy (L-T) w (markerCut (markerHistory D os) r a true) j w yes at hey
    change markerPolicy (L-T) w (markerCut (markerHistory D os) r a false) (j+1) k no at hen
    exact ⟨j,k,rfl,rfl,by rw [hlength]; exact hr,hk,hey,hen⟩

theorem marker_adaptive_history_bound (D : MarkerDomains) (L w s : Nat) (P : MarkerPlan)
    (hn : markerND D) (hL : ∀ r, r < D.length → L ≤ (markerDomain D r).length)
    (hp : markerHistoryPolicy D.length w [] s w P) :
    (L-s*w)^s * markerWins D P ≤ w^s * markerCount D := by
  have h := marker_policy_from_history D L (s*w) w P hn hL [] s w True.intro
    (by simp only [List.length_nil, Nat.zero_add, marker_fuel_full, Nat.le_refl]) hp
  exact marker_adaptive_rounds (L-s*w) w P D s hn h

def uniformMarkerDomains (L : Nat) : Nat → MarkerDomains
  | 0 => []
  | n+1 => digitAlphabet L :: uniformMarkerDomains L n

theorem uniform_marker_length (L : Nat) : ∀ n, (uniformMarkerDomains L n).length = n
  | 0 => rfl
  | n+1 => by simp only [uniformMarkerDomains, List.length_cons, uniform_marker_length L n]

theorem uniform_marker_nd (L : Nat) : ∀ n, markerND (uniformMarkerDomains L n)
  | 0 => trivial
  | n+1 => ⟨digitAlphabet_nodup L,uniform_marker_nd L n⟩

theorem uniform_marker_count (L : Nat) : ∀ n, markerCount (uniformMarkerDomains L n) = L^n
  | 0 => rfl
  | n+1 => by
    simp only [uniformMarkerDomains, markerCount, digitAlphabet_length, uniform_marker_count L n,
      Nat.pow_succ, Nat.mul_comm]

theorem uniform_marker_row (L : Nat) : ∀ n r, r < n →
    (markerDomain (uniformMarkerDomains L n) r).length = L
  | 0, r, h => by omega
  | n+1, 0, _ => digitAlphabet_length L
  | n+1, r+1, h => uniform_marker_row L n r (by omega)

theorem uniform_adaptive_history_bound (L n w s : Nat) (P : MarkerPlan)
    (hp : markerHistoryPolicy n w [] s w P) :
    (L-s*w)^s * markerWins (uniformMarkerDomains L n) P ≤ w^s * L^n := by
  have h := marker_adaptive_history_bound (uniformMarkerDomains L n) L w s P (uniform_marker_nd L n)
    (fun r hr => by
      rw [uniform_marker_length] at hr
      exact Nat.le_of_eq (uniform_marker_row L n r hr).symm)
    (by rw [uniform_marker_length]; exact hp)
  rw [uniform_marker_count] at h
  exact h

/-- The exact version of the hidden-marker probability factor in Lemma 4.3.
The hypothesis 2*s*w <= L implies L <= 2*(L-s*w). -/
theorem uniform_adaptive_half_margin (L n w s : Nat) (P : MarkerPlan)
    (hm : 2*(s*w) ≤ L) (hp : markerHistoryPolicy n w [] s w P) :
    L^s * markerWins (uniformMarkerDomains L n) P ≤ (2*w)^s * L^n := by
  have he : L ≤ 2*(L-s*w) := by omega
  have hpower : ∀ k : Nat, L^k ≤ (2*(L-s*w))^k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      simp only [Nat.pow_succ]
      exact Nat.mul_le_mul ih he
  have h := uniform_adaptive_history_bound L n w s P hp
  calc
    L^s * markerWins (uniformMarkerDomains L n) P ≤
      (2*(L-s*w))^s * markerWins (uniformMarkerDomains L n) P := Nat.mul_le_mul_right _ (hpower s)
    _ = 2^s * ((L-s*w)^s * markerWins (uniformMarkerDomains L n) P) := by
      rw [power_product, Nat.mul_assoc]
    _ ≤ 2^s * (w^s * L^n) := Nat.mul_le_mul_left _ h
    _ = (2*w)^s * L^n := by rw [power_product, Nat.mul_assoc]

#print axioms markerWorlds_length
#print axioms markerWorlds_mem
#print axioms markerWorlds_nodup
#print axioms markerFilter_mem
#print axioms markerCut_nd
#print axioms markerCut_length
#print axioms markerCut_fit
#print axioms markerCut_worlds
#print axioms markerHistory_nd
#print axioms markerHistory_length
#print axioms markerHistory_worlds
#print axioms marker_same_mass
#print axioms marker_cut_mass
#print axioms marker_filter_partition
#print axioms marker_count_partition
#print axioms markerDomain_nd
#print axioms marker_hit_list_short
#print axioms marker_hit_scaled
#print axioms markerCut_domain_other
#print axioms markerCut_domain_self
#print axioms marker_miss_list_bound
#print axioms marker_unhit_history_bound
#print axioms marker_budget_full
#print axioms marker_mass_add
#print axioms marker_wins_probe
#print axioms marker_leaf_true
#print axioms marker_leaf_false
#print axioms marker_round_bound
#print axioms marker_adaptive_rounds
#print axioms marker_trace_consistent
#print axioms marker_trace_replay
#print axioms marker_trace_product
#print axioms marker_history_append
#print axioms marker_history_ok_snoc
#print axioms marker_fuel_full
#print axioms marker_policy_from_history
#print axioms marker_adaptive_history_bound
#print axioms uniform_marker_length
#print axioms uniform_marker_nd
#print axioms uniform_marker_count
#print axioms uniform_marker_row
#print axioms uniform_adaptive_history_bound
#print axioms uniform_adaptive_half_margin

end GlobalSingletonEncoding

/-! G2b: restricted first-blocker process at a fixed lower world.
External addresses and active kernels are public inputs. Hidden addresses
can enter the search state only through equality-test observations.
The explicit positive memory and successful observations together represent U.
-/
namespace GlobalSingletonEncoding

abbrev RCAddress := Nat × Nat
abbrev RCExternal := Nat → Option Nat

structure RCTerm where
  lowerOk : Bool
  pos : List RCAddress
  neg : List RCAddress

def rcKnownAddr (r : Nat) : List MarkerObservation → Option Nat
  | [] => none
  | o :: os => if o.row = r ∧ o.hit = true then some o.addr else rcKnownAddr r os

theorem rcKnown_none_unhit (r : Nat) : ∀ os,
    rcKnownAddr r os = none → markerUnhit r os
  | [], _ => True.intro
  | o :: os, h => by
    by_cases he : o.row = r ∧ o.hit = true
    · simp only [rcKnownAddr, ite_eq_left he] at h
      cases h
    · have ht : rcKnownAddr r os = none := by
        simpa only [rcKnownAddr, ite_eq_right he] using h
      refine ⟨?_, rcKnown_none_unhit r os ht⟩
      intro hr
      cases hb : o.hit with
      | false => rfl
      | true => exact False.elim (he ⟨hr,hb⟩)

theorem rcKnown_sound (r a : Nat) (xs : List Nat) : ∀ os,
    markerConsistent xs os → rcKnownAddr r os = some a → markerTest r a xs = true
  | [], _, h => by cases h
  | o :: os, hc, h => by
    by_cases he : o.row = r ∧ o.hit = true
    · have hh : some o.addr = some a := by simpa only [rcKnownAddr, ite_eq_left he] using h
      have ha : o.addr = a := Option.some.inj hh
      have ht := hc.1
      rw [he.1, ha, he.2] at ht
      exact ht
    · exact rcKnown_sound r a xs os hc.2 (by simpa only [rcKnownAddr, ite_eq_right he] using h)

theorem rcTest_known (r a b : Nat) (xs : List Nat)
    (h : markerTest r a xs = true) : markerTest r b xs = markerEq a b := by
  induction xs generalizing r with
  | nil => cases r <;> simp [markerTest] at h
  | cons x xs ih =>
    cases r with
    | zero =>
      change markerEq x a = true at h
      have he : x = a := of_decide_eq_true h
      change markerEq x b = markerEq a b
      rw [he]
    | succ r => exact ih r h

theorem rcConsistent_snoc (xs : List Nat) (o : MarkerObservation) : ∀ os,
    markerConsistent xs os → markerTest o.row o.addr xs = o.hit →
    markerConsistent xs (os ++ [o])
  | [], _, h => ⟨h,True.intro⟩
  | _ :: os, hc, h => ⟨hc.1,rcConsistent_snoc xs o os hc.2 h⟩

def rcMem (p : RCAddress) : List RCAddress → Bool
  | [] => false
  | q :: qs => if p = q then true else rcMem p qs

def rcRemembered (U : List RCAddress) (os : List MarkerObservation) (p : RCAddress) : Bool :=
  match rcKnownAddr p.1 os with
  | none => rcMem p U
  | some a => if a = p.2 then true else rcMem p U

def rcVisible (ext : RCExternal) (os : List MarkerObservation) (r : Nat) : Option Nat :=
  match ext r with
  | some a => some a
  | none => rcKnownAddr r os

def rcPosOk (ext : RCExternal) (active : Nat → Bool) (os : List MarkerObservation)
    (p : RCAddress) : Bool := active p.1 && decide (rcVisible ext os p.1 = some p.2)

def rcClear (U : List RCAddress) (os : List MarkerObservation) : List RCAddress → Bool
  | [] => true
  | p :: ps => if rcRemembered U os p then false else rcClear U os ps

def rcEligible (ext : RCExternal) (active : Nat → Bool) (U : List RCAddress)
    (os : List MarkerObservation) (t : RCTerm) : Bool :=
  (t.lowerOk && t.pos.all (rcPosOk ext active os)) && rcClear U os t.neg

def rcFirst (ext : RCExternal) (active : Nat → Bool) (U : List RCAddress)
    (os : List MarkerObservation) : List RCTerm → Option RCTerm
  | [] => none
  | t :: ts => if rcEligible ext active U os t then some t else rcFirst ext active U os ts

theorem rcFirst_member (ext : RCExternal) (active : Nat → Bool) (U : List RCAddress)
    (os : List MarkerObservation) : ∀ F t,
    rcFirst ext active U os F = some t → t ∈ F ∧ rcEligible ext active U os t = true
  | [], _, h => by cases h
  | u :: us, t, h => by
    cases he : rcEligible ext active U os u with
    | false =>
      have ht : rcFirst ext active U os us = some t := by
        simpa only [rcFirst, he, Bool.false_eq_true, reduceIte] using h
      have hh := rcFirst_member ext active U os us t ht
      exact ⟨List.mem_cons_of_mem u hh.1,hh.2⟩
    | true =>
      have hh : some u = some t := by simpa only [rcFirst, he, reduceIte] using h
      have ht : u = t := Option.some.inj hh
      subst t
      exact ⟨List.Mem.head us,he⟩

theorem rcEligible_clear (ext : RCExternal) (active : Nat → Bool) (U : List RCAddress)
    (os : List MarkerObservation) (t : RCTerm) (h : rcEligible ext active U os t = true) :
    rcClear U os t.neg = true := by
  cases hc : rcClear U os t.neg with
  | true => rfl
  | false => simp only [rcEligible, hc, Bool.and_false] at h; cases h

theorem rcClear_not_known (U : List RCAddress) (os : List MarkerObservation) : ∀ ls p,
    rcClear U os ls = true → p ∈ ls → rcKnownAddr p.1 os ≠ some p.2
  | [], _, _, hm => by cases hm
  | z :: zs, p, h, hm => by
    cases hb : rcRemembered U os z with
    | true => simp only [rcClear, hb, reduceIte] at h; cases h
    | false =>
      have hh : rcClear U os zs = true := by
        simpa only [rcClear, hb, Bool.false_eq_true, reduceIte] using h
      rcases List.mem_cons.mp hm with he | ht
      · subst p
        intro hk
        simp [rcRemembered, hk] at hb
      · exact rcClear_not_known U os zs p hh ht

theorem rcSelected_no_known_block (ext : RCExternal) (active : Nat → Bool)
    (U : List RCAddress) (os : List MarkerObservation) (F : List RCTerm) (t : RCTerm)
    (xs : List Nat) (p : RCAddress) (hs : rcFirst ext active U os F = some t)
    (hp : p ∈ t.neg) (hc : markerConsistent xs os)
    (a : Nat) (ha : rcKnownAddr p.1 os = some a) : markerTest p.1 p.2 xs = false := by
  have hclear := rcEligible_clear ext active U os t (rcFirst_member ext active U os F t hs).2
  have hn := rcClear_not_known U os t.neg p hclear hp
  have ht := rcTest_known p.1 a p.2 xs (rcKnown_sound p.1 a xs os hc ha)
  rw [ht]
  cases he : markerEq a p.2 with
  | false => rfl
  | true =>
    have heq : a = p.2 := of_decide_eq_true he
    exact False.elim (hn (heq ▸ ha))

/-! An invalid hidden row is inert, as in a finite padded address space.
For an instance of Section 4, all actual hidden rows are indexed below n.
Known hidden blockers would be rejected by the eligibility test; the
abort branch below is a defensive check for arbitrary scanner inputs. -/
inductive RCAction where
  | skip
  | abort
  | ask

def rcAction (n : Nat) (ext : RCExternal) (active : Nat → Bool)
    (os : List MarkerObservation) (p : RCAddress) : RCAction :=
  if active p.1 then
    match ext p.1 with
    | some a => if a = p.2 then .abort else .skip
    | none =>
      match rcKnownAddr p.1 os with
      | some a => if a = p.2 then .abort else .skip
      | none => if p.1 < n then .ask else .skip
  else .skip

theorem rcAction_ask (n : Nat) (ext : RCExternal) (active : Nat → Bool)
    (os : List MarkerObservation) (p : RCAddress) (h : rcAction n ext active os p = .ask) :
    p.1 < n ∧ markerUnhit p.1 os := by
  unfold rcAction at h
  cases ha : active p.1 with
  | false => simp only [ha, Bool.false_eq_true, reduceIte] at h; cases h
  | true =>
    simp only [ha, reduceIte] at h
    cases he : ext p.1 with
    | some a =>
      simp only [he] at h
      split at h <;> cases h
    | none =>
      simp only [he] at h
      cases hk : rcKnownAddr p.1 os with
      | some a =>
        simp only [hk] at h
        split at h <;> cases h
      | none =>
        simp only [hk] at h
        by_cases hr : p.1 < n
        · exact ⟨hr,rcKnown_none_unhit p.1 os hk⟩
        · rw [ite_eq_right hr] at h
          cases h

/-! Independent world-side classifier: a remembered hidden address is
checked against the actual world rather than the remembered address.
The equality with rcAction is proved only for consistent observations. -/
def rcWorldAction (n : Nat) (ext : RCExternal) (active : Nat → Bool)
    (xs : List Nat) (os : List MarkerObservation) (p : RCAddress) : RCAction :=
  if active p.1 then
    match ext p.1 with
    | some a => if a = p.2 then .abort else .skip
    | none =>
      match rcKnownAddr p.1 os with
      | some _ => if markerTest p.1 p.2 xs then .abort else .skip
      | none => if p.1 < n then .ask else .skip
  else .skip

theorem rcWorldAction_eq (n : Nat) (ext : RCExternal) (active : Nat → Bool)
    (xs : List Nat) (os : List MarkerObservation) (p : RCAddress) (hc : markerConsistent xs os) :
    rcWorldAction n ext active xs os p = rcAction n ext active os p := by
  cases ha : active p.1 with
  | false => simp only [rcWorldAction, rcAction, ha, Bool.false_eq_true, reduceIte]
  | true =>
    simp only [rcWorldAction, rcAction, ha, reduceIte]
    cases he : ext p.1 with
    | some a => rfl
    | none =>
      cases hk : rcKnownAddr p.1 os with
      | none => rfl
      | some a =>
        have ht := rcTest_known p.1 a p.2 xs (rcKnown_sound p.1 a xs os hc hk)
        by_cases heq : a = p.2
        · have hb : markerEq a p.2 = true := decide_eq_true heq
          simp only [ht, hb, reduceIte, ite_eq_left heq]
        · have hb : markerEq a p.2 = false := by
            cases hh : markerEq a p.2 with
            | false => rfl
            | true => exact False.elim (heq (of_decide_eq_true hh))
          simp only [ht, hb, Bool.false_eq_true, reduceIte, ite_eq_right heq]

/-! A round scans a fixed, ordered list of negative addresses. Only an ask
node reads a hidden value. A hit restarts the full positive search using
next; exhaustion or an external blocker cannot complete this round. -/
def rcScanPlan (n : Nat) (ext : RCExternal) (active : Nat → Bool)
    (next : List MarkerObservation → MarkerPlan) : List RCAddress → List MarkerObservation → MarkerPlan
  | [], _ => .leaf false
  | p :: ps, os =>
    match rcAction n ext active os p with
    | .skip => rcScanPlan n ext active next ps os
    | .abort => .leaf false
    | .ask => .probe p.1 p.2 (next (os ++ [⟨p.1,p.2,true⟩]))
        (rcScanPlan n ext active next ps (os ++ [⟨p.1,p.2,false⟩]))

def rcScanWorld (n : Nat) (ext : RCExternal) (active : Nat → Bool) (xs : List Nat)
    (next : List MarkerObservation → Bool) : List RCAddress → List MarkerObservation → Bool
  | [], _ => false
  | p :: ps, os =>
    match rcWorldAction n ext active xs os p with
    | .skip => rcScanWorld n ext active xs next ps os
    | .abort => false
    | .ask => if markerTest p.1 p.2 xs then next (os ++ [⟨p.1,p.2,true⟩])
        else rcScanWorld n ext active xs next ps (os ++ [⟨p.1,p.2,false⟩])

theorem rcScan_policy (n w s : Nat) (ext : RCExternal) (active : Nat → Bool)
    (next : List MarkerObservation → MarkerPlan)
    (hn : ∀ os, markerHistoryPolicy n w os s w (next os)) : ∀ ls os c,
    ls.length ≤ c → markerHistoryPolicy n w os (s+1) c (rcScanPlan n ext active next ls os)
  | [], _, _, _ => by
    intro h; cases h
  | p :: ps, os, c, hc => by
    have hl : ps.length+1 ≤ c := hc
    cases he : rcAction n ext active os p with
    | skip =>
      simpa only [rcScanPlan, he] using rcScan_policy n w s ext active next hn ps os c (by omega)
    | abort =>
      simp only [rcScanPlan, he, markerHistoryPolicy]
      intro h; cases h
    | ask =>
      have hh := rcAction_ask n ext active os p he
      cases c with
      | zero => exfalso; omega
      | succ k =>
        simp only [rcScanPlan, he, markerHistoryPolicy]
        exact ⟨s,k,rfl,rfl,hh.1,hh.2,hn _,
          rcScan_policy n w s ext active next hn ps (os ++ [⟨p.1,p.2,false⟩]) k (by omega)⟩

theorem rcScan_replay (n : Nat) (ext : RCExternal) (active : Nat → Bool) (xs : List Nat)
    (nextP : List MarkerObservation → MarkerPlan) (nextW : List MarkerObservation → Bool)
    (hn : ∀ os, markerConsistent xs os → markerAccept (nextP os) xs = nextW os) : ∀ ls os,
    markerConsistent xs os →
    markerAccept (rcScanPlan n ext active nextP ls os) xs = rcScanWorld n ext active xs nextW ls os
  | [], _, _ => rfl
  | p :: ps, os, hc => by
    have hw := rcWorldAction_eq n ext active xs os p hc
    cases he : rcAction n ext active os p with
    | skip =>
      simpa only [rcScanPlan, rcScanWorld, hw, he] using
        rcScan_replay n ext active xs nextP nextW hn ps os hc
    | abort => simp only [rcScanPlan, rcScanWorld, hw, he, markerAccept]
    | ask =>
      cases hb : markerTest p.1 p.2 xs with
      | true =>
        have hobs := rcConsistent_snoc xs ⟨p.1,p.2,true⟩ os hc hb
        simpa only [rcScanPlan, rcScanWorld, hw, he, markerAccept, hb, reduceIte] using hn _ hobs
      | false =>
        have hobs := rcConsistent_snoc xs ⟨p.1,p.2,false⟩ os hc hb
        simpa only [rcScanPlan, rcScanWorld, hw, he, markerAccept, hb, Bool.false_eq_true, reduceIte] using
          rcScan_replay n ext active xs nextP nextW hn ps _ hobs

def rcPlan (n : Nat) (ext : RCExternal) (active : Nat → Bool) (F : List RCTerm) :
    Nat → List RCAddress → List MarkerObservation → MarkerPlan
  | 0, _, _ => .leaf true
  | s+1, U, os =>
    match rcFirst ext active U os F with
    | none => .leaf false
    | some t => rcScanPlan n ext active (fun hs => rcPlan n ext active F s (t.pos ++ U) hs) t.neg os

def rcWorld (n : Nat) (ext : RCExternal) (active : Nat → Bool) (F : List RCTerm) (xs : List Nat) :
    Nat → List RCAddress → List MarkerObservation → Bool
  | 0, _, _ => true
  | s+1, U, os =>
    match rcFirst ext active U os F with
    | none => false
    | some t => rcScanWorld n ext active xs (fun hs => rcWorld n ext active F xs s (t.pos ++ U) hs) t.neg os

theorem rcPlan_policy (n w : Nat) (ext : RCExternal) (active : Nat → Bool) (F : List RCTerm)
    (hwidth : ∀ t, t ∈ F → t.neg.length ≤ w) : ∀ s U os,
    markerHistoryPolicy n w os s w (rcPlan n ext active F s U os)
  | 0, _, _ => by intro _; rfl
  | s+1, U, os => by
    cases hf : rcFirst ext active U os F with
    | none =>
      simp only [rcPlan, hf, markerHistoryPolicy]
      intro h; cases h
    | some t =>
      have ht := rcFirst_member ext active U os F t hf
      simp only [rcPlan, hf]
      exact rcScan_policy n w s ext active _ (fun hs => rcPlan_policy n w ext active F hwidth s (t.pos ++ U) hs)
        t.neg os w (hwidth t ht.1)

theorem rcPlan_replay (n : Nat) (ext : RCExternal) (active : Nat → Bool) (F : List RCTerm)
    (xs : List Nat) : ∀ s U os, markerConsistent xs os →
    markerAccept (rcPlan n ext active F s U os) xs = rcWorld n ext active F xs s U os
  | 0, _, _, _ => rfl
  | s+1, U, os, hc => by
    cases hf : rcFirst ext active U os F with
    | none => simp only [rcPlan, rcWorld, hf, markerAccept]
    | some t =>
      simp only [rcPlan, rcWorld, hf]
      exact rcScan_replay n ext active xs _ _
        (fun hs h => rcPlan_replay n ext active F xs s (t.pos ++ U) hs h) t.neg os hc

def rcWins (D : MarkerDomains) (ext : RCExternal) (active : Nat → Bool) (F : List RCTerm)
    (s : Nat) : Nat := massSum (fun xs => if rcWorld D.length ext active F xs s [] [] then 1 else 0)
      (markerWorlds D)

theorem rcWins_eq (D : MarkerDomains) (ext : RCExternal) (active : Nat → Bool) (F : List RCTerm)
    (s : Nat) : rcWins D ext active F s = markerWins D (rcPlan D.length ext active F s [] []) := by
  unfold rcWins markerWins
  apply massSum_congr
  intro xs _
  rw [rcPlan_replay D.length ext active F xs s [] [] True.intro]

theorem rc_adaptive_bound (D : MarkerDomains) (L w s : Nat) (ext : RCExternal)
    (active : Nat → Bool) (F : List RCTerm) (hwidth : ∀ t, t ∈ F → t.neg.length ≤ w)
    (hn : markerND D) (hL : ∀ r, r < D.length → L ≤ (markerDomain D r).length) :
    (L-s*w)^s * rcWins D ext active F s ≤ w^s * markerCount D := by
  rw [rcWins_eq]
  exact marker_adaptive_history_bound D L w s _ hn hL (rcPlan_policy D.length w ext active F hwidth s [] [])

theorem rc_uniform_half_margin (L n w s : Nat) (ext : RCExternal)
    (active : Nat → Bool) (F : List RCTerm) (hwidth : ∀ t, t ∈ F → t.neg.length ≤ w)
    (hm : 2*(s*w) ≤ L) :
    L^s * rcWins (uniformMarkerDomains L n) ext active F s ≤ (2*w)^s * L^n := by
  rw [rcWins_eq, uniform_marker_length]
  exact uniform_adaptive_half_margin L n w s _ hm (rcPlan_policy n w ext active F hwidth s [] [])

/-! Exact meaning of the split memory. These lemmas make explicit that
no actual hidden address is consulted by the positive search. -/
def rcHitMem (p : RCAddress) : List MarkerObservation → Prop
  | [] => False
  | o :: os => (o.row = p.1 ∧ o.addr = p.2 ∧ o.hit = true) ∨ rcHitMem p os

theorem rcKnown_hit_mem (p : RCAddress) : ∀ os,
    rcKnownAddr p.1 os = some p.2 → rcHitMem p os
  | [], h => by cases h
  | o :: os, h => by
    by_cases he : o.row = p.1 ∧ o.hit = true
    · have hh : some o.addr = some p.2 := by simpa only [rcKnownAddr, ite_eq_left he] using h
      exact Or.inl ⟨he.1,Option.some.inj hh,he.2⟩
    · exact Or.inr (rcKnown_hit_mem p os (by simpa only [rcKnownAddr, ite_eq_right he] using h))

theorem rcHitMem_sound (p : RCAddress) (xs : List Nat) : ∀ os,
    markerConsistent xs os → rcHitMem p os → markerTest p.1 p.2 xs = true
  | [], _, h => False.elim h
  | o :: os, hc, h => by
    rcases h with he | ht
    · have hh := hc.1
      rw [he.1, he.2.1, he.2.2] at hh
      exact hh
    · exact rcHitMem_sound p xs os hc.2 ht

theorem rcHitMem_known (p : RCAddress) (xs : List Nat) : ∀ os,
    markerConsistent xs os → rcHitMem p os → rcKnownAddr p.1 os = some p.2
  | [], _, h => False.elim h
  | o :: os, hc, hm => by
    by_cases he : o.row = p.1 ∧ o.hit = true
    · have ht := hc.1
      rw [he.1, he.2] at ht
      have hb := rcHitMem_sound p xs (o::os) hc hm
      have hh := rcTest_known p.1 o.addr p.2 xs ht
      rw [hb] at hh
      have ha : o.addr = p.2 := of_decide_eq_true hh.symm
      simp only [rcKnownAddr, ite_eq_left he, ha]
    · have hr : rcHitMem p os := by
        rcases hm with hl | hr
        · exact False.elim (he ⟨hl.1,hl.2.2⟩)
        · exact hr
      simpa only [rcKnownAddr, ite_eq_right he] using rcHitMem_known p xs os hc.2 hr

theorem rcMem_spec (p : RCAddress) : ∀ U, rcMem p U = true ↔ p ∈ U
  | [] => by
    constructor
    · intro h; cases h
    · intro h; cases h
  | z :: zs => by
    by_cases he : p = z
    · subst z
      constructor
      · intro _; exact List.Mem.head zs
      · intro _; simp [rcMem]
    · rw [rcMem, ite_eq_right he, rcMem_spec p zs, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun hh => False.elim (he hh)) id⟩

theorem rcRemembered_spec (U : List RCAddress) (os : List MarkerObservation)
    (xs : List Nat) (p : RCAddress) (hc : markerConsistent xs os) :
    rcRemembered U os p = true ↔ p ∈ U ∨ rcHitMem p os := by
  cases hk : rcKnownAddr p.1 os with
  | none =>
    rw [rcRemembered, hk, rcMem_spec]
    exact ⟨Or.inl, fun h => h.elim id (fun hh => by
      have he := rcHitMem_known p xs os hc hh
      rw [hk] at he; cases he)⟩
  | some a =>
    by_cases ha : a = p.2
    · subst a
      constructor
      · intro _; exact Or.inr (rcKnown_hit_mem p os hk)
      · intro _; simp [rcRemembered, hk]
    · simp only [rcRemembered, hk, ha, ite_false, rcMem_spec]
      exact ⟨Or.inl, fun h => h.elim id (fun hh => by
        have he := rcHitMem_known p xs os hc hh
        rw [hk] at he
        exact False.elim (ha (Option.some.inj he)))⟩

theorem rcPosOk_spec (ext : RCExternal) (active : Nat → Bool)
    (os : List MarkerObservation) (p : RCAddress) : rcPosOk ext active os p = true ↔
    active p.1 = true ∧ rcVisible ext os p.1 = some p.2 := by
  cases ha : active p.1 with
  | false =>
    constructor
    · intro h
      simp only [rcPosOk, ha, Bool.false_and] at h
      cases h
    · intro h; cases h.1
  | true =>
    constructor
    · intro h
      have hb : decide (rcVisible ext os p.1 = some p.2) = true := by
        simpa only [rcPosOk, ha, Bool.true_and] using h
      exact ⟨rfl,of_decide_eq_true hb⟩
    · intro h
      have hb : decide (rcVisible ext os p.1 = some p.2) = true := decide_eq_true h.2
      simpa only [rcPosOk, ha, Bool.true_and] using hb

theorem rcVisible_sound (ext : RCExternal) (os : List MarkerObservation) (xs : List Nat)
    (r a : Nat) (hc : markerConsistent xs os) (hv : rcVisible ext os r = some a) :
    ext r = some a ∨ (ext r = none ∧ rcKnownAddr r os = some a ∧ markerTest r a xs = true) := by
  cases he : ext r with
  | some b =>
    have hh : some b = some a := by simpa only [rcVisible, he] using hv
    exact Or.inl hh
  | none =>
    have hh : rcKnownAddr r os = some a := by simpa only [rcVisible, he] using hv
    exact Or.inr ⟨rfl,hh,rcKnown_sound r a xs os hc hh⟩

theorem rcFirst_prefix (ext : RCExternal) (active : Nat → Bool) (U : List RCAddress)
    (os : List MarkerObservation) : ∀ F t,
    rcFirst ext active U os F = some t →
    ∃ pre post, F = pre ++ t :: post ∧
      (∀ z, z ∈ pre → rcEligible ext active U os z = false) ∧ rcEligible ext active U os t = true
  | [], _, h => by cases h
  | z :: zs, t, h => by
    cases he : rcEligible ext active U os z with
    | true =>
      have hh : some z = some t := by simpa only [rcFirst, he, reduceIte] using h
      have ht : z = t := Option.some.inj hh
      subst t
      refine ⟨[],zs,rfl,?_,he⟩
      intro u hu; cases hu
    | false =>
      have ht : rcFirst ext active U os zs = some t := by
        simpa only [rcFirst, he, Bool.false_eq_true, reduceIte] using h
      obtain ⟨pre,post,hp,hh,htrue⟩ := rcFirst_prefix ext active U os zs t ht
      refine ⟨z::pre,post,?_,?_,htrue⟩
      · exact congrArg (fun x => z :: x) hp
      · intro u hu
        rcases List.mem_cons.mp hu with e | hm
        · subst u; exact he
        · exact hh u hm

#print axioms rcPosOk_spec
#print axioms rcVisible_sound
#print axioms rcFirst_prefix
#print axioms rcKnown_hit_mem
#print axioms rcHitMem_sound
#print axioms rcHitMem_known
#print axioms rcMem_spec
#print axioms rcRemembered_spec
#print axioms rcKnown_none_unhit
#print axioms rcKnown_sound
#print axioms rcTest_known
#print axioms rcConsistent_snoc
#print axioms rcFirst_member
#print axioms rcEligible_clear
#print axioms rcClear_not_known
#print axioms rcSelected_no_known_block
#print axioms rcAction_ask
#print axioms rcWorldAction_eq
#print axioms rcScan_policy
#print axioms rcScan_replay
#print axioms rcPlan_policy
#print axioms rcPlan_replay
#print axioms rcWins_eq
#print axioms rc_adaptive_bound
#print axioms rc_uniform_half_margin

end GlobalSingletonEncoding

/-! G2c1: exact finite mass of capture masks and reachable transcripts.
The requirements are coordinate-indexed: each coordinate is either unconstrained,
required false, or required true. No coordinate can carry contradictory requirements.
Extraction of these requirements from the actual process remains a separate obligation. -/
namespace GlobalSingletonEncoding

abbrev TCRequirements := List (Option Bool)

def tcWeight (z o : Nat) (b : Bool) : Nat := if b then o else z

def tcMatch : TCRequirements → List Bool → Bool
  | [], [] => true
  | none :: rs, _ :: bs => tcMatch rs bs
  | some b :: rs, x :: bs => if x = b then tcMatch rs bs else false
  | _, _ => false

def tcFactor (z o : Nat) : Option Bool → Nat
  | none => z+o
  | some false => z
  | some true => o

def tcProduct (z o : Nat) : TCRequirements → Nat
  | [] => 1
  | r :: rs => tcFactor z o r * tcProduct z o rs

def tcEventMass (z o n : Nat) (rs : TCRequirements) : Nat :=
  massSum (fun bs => if tcMatch rs bs then wordWeight (tcWeight z o) bs else 0)
    (finiteWords [false,true] n)

theorem tcMass_mono {α : Type} (U V : α → Nat) : ∀ xs : List α,
    (∀ x, x ∈ xs → U x ≤ V x) → massSum U xs ≤ massSum V xs
  | [], _ => Nat.le_refl 0
  | x::xs, h => Nat.add_le_add (h x (List.Mem.head xs))
      (tcMass_mono U V xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem tcMass_add {α : Type} (U V : α → Nat) : ∀ xs : List α,
    massSum (fun x => U x + V x) xs = massSum U xs + massSum V xs
  | [] => rfl
  | x::xs => by simp only [massSum, tcMass_add U V xs, Nat.add_left_comm, Nat.add_comm]

theorem tcExpand_bool (W : List Bool → Nat) (xs : List (List Bool)) :
    massSum W (expandWords [false,true] xs) =
      massSum (fun bs => W (false::bs)) xs + massSum (fun bs => W (true::bs)) xs := by
  simp only [expandWords, massSum_append, prependWords, massSum_map, massSum, Nat.add_zero]

theorem tcWord_event_step (z o : Nat) (r : Option Bool) (rs : TCRequirements)
    (b : Bool) (bs : List Bool) :
    (if tcMatch (r::rs) (b::bs) then wordWeight (tcWeight z o) (b::bs) else 0) =
      (if (match r with | none => true | some x => decide (x = b)) then tcWeight z o b else 0) *
      (if tcMatch rs bs then wordWeight (tcWeight z o) bs else 0) := by
  cases r with
  | none => cases h : tcMatch rs bs <;> cases b <;>
      simp only [tcMatch, wordWeight, tcWeight, h, Bool.false_eq_true, reduceIte, Nat.mul_zero]
  | some x => cases x <;> cases b <;> cases h : tcMatch rs bs <;>
      simp [tcMatch, wordWeight, tcWeight, h]

theorem tcFactor_sum (z o : Nat) (r : Option Bool) :
    (if (match r with | none => true | some x => decide (x = false)) then tcWeight z o false else 0) +
    (if (match r with | none => true | some x => decide (x = true)) then tcWeight z o true else 0) =
      tcFactor z o r := by
  cases r with
  | none => rfl
  | some b => cases b <;> simp [tcWeight, tcFactor]

/-- Exact enumerated event mass, not just a recursively defined product. -/
theorem tc_event_product (z o : Nat) : ∀ rs,
    tcEventMass z o rs.length rs = tcProduct z o rs
  | [] => rfl
  | r::rs => by
    unfold tcEventMass
    rw [List.length_cons, finiteWords, tcExpand_bool]
    let V := fun bs => if tcMatch rs bs then wordWeight (tcWeight z o) bs else 0
    let k0 := if (match r with | none => true | some x => decide (x = false)) then tcWeight z o false else 0
    let k1 := if (match r with | none => true | some x => decide (x = true)) then tcWeight z o true else 0
    have h0 : massSum (fun bs => if tcMatch (r::rs) (false::bs) then
        wordWeight (tcWeight z o) (false::bs) else 0) (finiteWords [false,true] rs.length) =
        k0 * massSum V (finiteWords [false,true] rs.length) := by
      calc
        _ = massSum (fun bs => k0 * V bs) (finiteWords [false,true] rs.length) :=
          massSum_congr _ _ _ (fun bs _ => tcWord_event_step z o r rs false bs)
        _ = _ := massSum_scale V k0 _
    have h1 : massSum (fun bs => if tcMatch (r::rs) (true::bs) then
        wordWeight (tcWeight z o) (true::bs) else 0) (finiteWords [false,true] rs.length) =
        k1 * massSum V (finiteWords [false,true] rs.length) := by
      calc
        _ = massSum (fun bs => k1 * V bs) (finiteWords [false,true] rs.length) :=
          massSum_congr _ _ _ (fun bs _ => tcWord_event_step z o r rs true bs)
        _ = _ := massSum_scale V k1 _
    rw [h0, h1, ← Nat.add_mul]
    have hk : k0+k1 = tcFactor z o r := tcFactor_sum z o r
    rw [hk]
    change tcFactor z o r * tcEventMass z o rs.length rs = tcProduct z o (r::rs)
    rw [tc_event_product z o rs]; rfl

theorem tc_total_mass (z o n : Nat) :
    massSum (wordWeight (tcWeight z o)) (finiteWords [false,true] n) = (z+o)^n := by
  have h : massSum (tcWeight z o) [false,true] = z+o := by
    simp only [massSum, tcWeight, Bool.false_eq_true, reduceIte, Nat.add_zero]
  calc
    _ = (massSum (tcWeight z o) [false,true])^n := finiteWords_weight (tcWeight z o) [false,true] n
    _ = _ := congrArg (fun x : Nat => x^n) h

def tcZeros : TCRequirements → Nat
  | [] => 0
  | some false :: rs => tcZeros rs + 1
  | _ :: rs => tcZeros rs

def tcOnes : TCRequirements → Nat
  | [] => 0
  | some true :: rs => tcOnes rs + 1
  | _ :: rs => tcOnes rs

def tcFree : TCRequirements → Nat
  | [] => 0
  | none :: rs => tcFree rs + 1
  | _ :: rs => tcFree rs

theorem tc_counts : ∀ rs : TCRequirements, tcZeros rs + tcOnes rs + tcFree rs = rs.length
  | [] => rfl
  | r::rs => by
    have h := tc_counts rs
    cases r with
    | none => simp only [tcZeros, tcOnes, tcFree, List.length_cons]; omega
    | some b => cases b <;> simp only [tcZeros, tcOnes, tcFree, List.length_cons] <;> omega

theorem tc_product_formula (z o : Nat) : ∀ rs,
    tcProduct z o rs = z^(tcZeros rs)*o^(tcOnes rs)*(z+o)^(tcFree rs)
  | [] => rfl
  | r::rs => by
    cases r with
    | none => simp only [tcProduct, tcFactor, tcZeros, tcOnes, tcFree,
        tc_product_formula z o rs, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    | some b => cases b <;> simp only [tcProduct, tcFactor, tcZeros, tcOnes, tcFree,
        tc_product_formula z o rs, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem tc_pow_mono (x y : Nat) (h : x ≤ y) : ∀ n, x^n ≤ y^n
  | 0 => Nat.le_refl 1
  | n+1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (tc_pow_mono x y h n) h

/-- A hidden row is true, an external row is false. Each hidden choice has
weight 1 and each external choice weight w (denominator w+1). -/
theorem tc_capture_exact (w : Nat) (rs : TCRequirements) :
    tcEventMass w 1 rs.length rs = w^(tcZeros rs)*(w+1)^(tcFree rs) := by
  rw [tc_event_product, tc_product_formula]
  simp only [Nat.one_pow, Nat.mul_one]

/-- Capture probability >= (w^w/(w+1)^(w+1))^s.
The mask contains s distinct blocker rows and at most ws external rows.
All denominators are cleared; the theorem is also valid for w=0. -/
theorem tc_capture_lower (w s : Nat) (rs : TCRequirements)
    (hh : tcOnes rs = s) (he : tcZeros rs ≤ w*s) :
    w^(w*s)*(w+1)^rs.length ≤
      (w+1)^((w+1)*s)*tcEventMass w 1 rs.length rs := by
  let e := tcZeros rs
  let f := tcFree rs
  let d := w*s-e
  have hd : e+d = w*s := by dsimp [e,d]; omega
  have hn : rs.length = e+s+f := by
    have h := tc_counts rs
    rw [hh] at h
    exact h.symm
  have hpower := tc_pow_mono w (w+1) (Nat.le_succ w) d
  have hexp : (w+1)*s = e+s+d := by rw [Nat.add_mul, Nat.one_mul, ← hd]; omega
  rw [tc_capture_exact, hn, hexp, ← hd]
  change w^(e+d)*(w+1)^(e+s+f) ≤ (w+1)^(e+s+d)*(w^e*(w+1)^f)
  rw [Nat.pow_add w e d, Nat.pow_add (w+1) (e+s) f, Nat.pow_add (w+1) (e+s) d]
  calc
    _ = (w^e*(w+1)^(e+s)*(w+1)^f)*w^d := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (w^e*(w+1)^(e+s)*(w+1)^f)*(w+1)^d := Nat.mul_le_mul_left _ hpower
    _ = _ := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-! Reachability: false requirements need no free coordinate; true
requirements need a free coordinate. Auxiliary assignments have odds a:q. -/
def tcReachReq : TCRequirements → TCRequirements
  | [] => []
  | some true :: rs => some true :: tcReachReq rs
  | _ :: rs => none :: tcReachReq rs

theorem tc_reach_length : ∀ rs, (tcReachReq rs).length = rs.length
  | [] => rfl
  | r::rs => by
    cases r with
    | none => simp only [tcReachReq, List.length_cons, tc_reach_length rs]
    | some b => cases b <;> simp only [tcReachReq, List.length_cons, tc_reach_length rs]

def tcQueries (rs : TCRequirements) : Nat := tcZeros rs + tcOnes rs

theorem tc_reach_product (a q : Nat) (ha : a ≤ q) : ∀ rs,
    tcProduct (q-a) a (tcReachReq rs) = a^(tcOnes rs)*q^(tcZeros rs+tcFree rs)
  | [] => rfl
  | r::rs => by
    have hq : q-a+a=q := Nat.sub_add_cancel ha
    cases r with
    | none =>
      simp only [tcReachReq, tcProduct, tcFactor, hq, tc_reach_product a q ha rs, tcOnes, tcZeros, tcFree,
        ← Nat.add_assoc, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
    | some b =>
      cases b with
      | false =>
        have he : tcZeros rs+1+tcFree rs = tcZeros rs+tcFree rs+1 := by omega
        simp only [tcReachReq, tcProduct, tcFactor, hq, tc_reach_product a q ha rs, tcOnes, tcZeros, tcFree,
          he, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
      | true =>
        simp only [tcReachReq, tcProduct, tcFactor, tc_reach_product a q ha rs, tcOnes, tcZeros, tcFree,
          Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

def tcReachMass (a q : Nat) (rs : TCRequirements) : Nat :=
  tcEventMass (q-a) a rs.length (tcReachReq rs)

def tcAuxMass (a q : Nat) (rs : TCRequirements) : Nat := tcEventMass q a rs.length rs

theorem tc_reach_exact (a q : Nat) (ha : a ≤ q) (rs : TCRequirements) :
    tcReachMass a q rs = a^(tcOnes rs)*q^(tcZeros rs+tcFree rs) := by
  unfold tcReachMass
  rw [← tc_reach_length rs, tc_event_product, tc_reach_product a q ha]

theorem tc_aux_exact (a q : Nat) (rs : TCRequirements) :
    tcAuxMass a q rs = q^(tcZeros rs)*a^(tcOnes rs)*(q+a)^(tcFree rs) := by
  rw [tcAuxMass, tc_event_product, tc_product_formula]

/-- Exact transcript likelihood identity. No division and no asymptotics. -/
theorem tc_reach_identity (a q : Nat) (ha : a ≤ q) (rs : TCRequirements) :
    tcReachMass a q rs*(q+a)^rs.length*q^(tcQueries rs) =
      tcAuxMass a q rs*q^rs.length*(q+a)^(tcQueries rs) := by
  rw [tc_reach_exact a q ha, tc_aux_exact]
  have h := tc_counts rs
  rw [← h]
  unfold tcQueries
  simp only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Bound padded to a common query budget D, for later summation. -/
theorem tc_reach_padded (a q D : Nat) (ha : a ≤ q) (rs : TCRequirements)
    (hd : tcQueries rs ≤ D) :
    tcReachMass a q rs*(q+a)^rs.length*q^D ≤
      tcAuxMass a q rs*q^rs.length*(q+a)^D := by
  let k := D-tcQueries rs
  have he : D=tcQueries rs+k := by dsimp [k]; omega
  rw [he, Nat.pow_add q (tcQueries rs) k, Nat.pow_add (q+a) (tcQueries rs) k]
  calc
    _ = (tcReachMass a q rs*(q+a)^rs.length*q^(tcQueries rs))*q^k := by
      simp only [Nat.mul_assoc]
    _ = (tcAuxMass a q rs*q^rs.length*(q+a)^(tcQueries rs))*q^k := by
      rw [tc_reach_identity a q ha]
    _ ≤ (tcAuxMass a q rs*q^rs.length*(q+a)^(tcQueries rs))*(q+a)^k :=
      Nat.mul_le_mul_left _ (tc_pow_mono q (q+a) (by omega) k)
    _ = _ := by simp only [Nat.mul_assoc]

/-! Union of masks on an explicit finite universe. -/
def tcAny (rs : List TCRequirements) (bs : List Bool) : Bool := rs.any (fun r => tcMatch r bs)

def tcUnionMass (z o n : Nat) (rs : List TCRequirements) : Nat :=
  massSum (fun bs => if tcAny rs bs then wordWeight (tcWeight z o) bs else 0)
    (finiteWords [false,true] n)

theorem tc_union_cons (z o n : Nat) (r : TCRequirements) (rs : List TCRequirements) :
    tcUnionMass z o n (r::rs) ≤ tcEventMass z o n r + tcUnionMass z o n rs := by
  unfold tcUnionMass tcEventMass
  rw [← tcMass_add]
  apply tcMass_mono
  intro bs _
  change (if tcMatch r bs || tcAny rs bs then wordWeight (tcWeight z o) bs else 0) ≤
    (if tcMatch r bs then wordWeight (tcWeight z o) bs else 0) +
    (if tcAny rs bs then wordWeight (tcWeight z o) bs else 0)
  cases h : tcMatch r bs <;> cases ht : tcAny rs bs <;>
    simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, reduceIte, Nat.zero_add, Nat.add_zero] <;> omega

theorem tc_union_bound (z o n : Nat) : ∀ rs : List TCRequirements,
    tcUnionMass z o n rs ≤ massSum (tcEventMass z o n) rs
  | [] => by
    unfold tcUnionMass
    change massSum (fun _ : List Bool => 0) (finiteWords [false,true] n) ≤ 0
    rw [massSum_const, Nat.zero_mul]
    exact Nat.le_refl _
  | r::rs => Nat.le_trans (tc_union_cons z o n r rs)
      (Nat.add_le_add_left (tc_union_bound z o n rs) (tcEventMass z o n r))

/-- Semantic disjointness rather than mere distinctness of the encodings. -/
def tcDisjoint (n : Nat) : List TCRequirements → Prop
  | [] => True
  | r::rs => (∀ bs, bs ∈ finiteWords [false,true] n → tcMatch r bs = true → tcAny rs bs = false)
      ∧ tcDisjoint n rs

theorem tc_union_disjoint (z o n : Nat) : ∀ rs : List TCRequirements, tcDisjoint n rs →
    tcUnionMass z o n rs = massSum (tcEventMass z o n) rs
  | [], _ => by
    unfold tcUnionMass
    change massSum (fun _ : List Bool => 0) (finiteWords [false,true] n) = 0
    rw [massSum_const, Nat.zero_mul]
  | r::rs, h => by
    change tcUnionMass z o n (r::rs) = tcEventMass z o n r + massSum (tcEventMass z o n) rs
    rw [← tc_union_disjoint z o n rs h.2]
    unfold tcUnionMass tcEventMass
    rw [← tcMass_add]
    apply massSum_congr
    intro bs hm
    change (if tcMatch r bs || tcAny rs bs then wordWeight (tcWeight z o) bs else 0) =
      (if tcMatch r bs then wordWeight (tcWeight z o) bs else 0) +
      (if tcAny rs bs then wordWeight (tcWeight z o) bs else 0)
    cases hr : tcMatch r bs with
    | false => simp only [Bool.false_or, Bool.false_eq_true, reduceIte, Nat.zero_add]
    | true =>
      have hh := h.1 bs hm hr
      simp only [hh, Bool.true_or, Bool.false_eq_true, reduceIte, Nat.add_zero]

/-- Main summed reachable-branch factor for a disjoint family of transcripts.
The reachability events may overlap; only auxiliary full-world events must be disjoint.
No independence between different transcripts is assumed. -/
theorem tc_reachable_family (a q n D : Nat) (ha : a ≤ q) (rs : List TCRequirements)
    (hl : ∀ r, r ∈ rs → r.length = n)
    (hd : ∀ r, r ∈ rs → tcQueries r ≤ D)
    (hdis : tcDisjoint n rs) :
    ((q+a)^n*q^D)*tcUnionMass (q-a) a n (rs.map tcReachReq) ≤
      (q^n*(q+a)^D)*tcUnionMass q a n rs := by
  have hu := tc_union_bound (q-a) a n (rs.map tcReachReq)
  rw [massSum_map] at hu
  have hpoint : ∀ r, r ∈ rs →
      ((q+a)^n*q^D)*tcEventMass (q-a) a n (tcReachReq r) ≤
        (q^n*(q+a)^D)*tcEventMass q a n r := by
    intro r hr
    have h := tc_reach_padded a q D ha r (hd r hr)
    unfold tcReachMass tcAuxMass at h
    rw [hl r hr] at h
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hs := tcMass_mono _ _ rs hpoint
  rw [massSum_scale, massSum_scale, ← tc_union_disjoint q a n rs hdis] at hs
  exact Nat.le_trans (Nat.mul_le_mul_left _ hu) hs

/-! One round of trace replay: restricting the eligible set cannot move an
already retained first eligible term. The full multi-round extraction,
role disjointness and transcript-family construction are not assumed here. -/
theorem tc_first_transport (ext full : RCExternal) (active : Nat → Bool)
    (U : List RCAddress) (os : List MarkerObservation) : ∀ F t,
    (∀ z, z ∈ F → rcEligible ext active U os z = true → rcEligible full active U os z = true) →
    rcFirst full active U os F = some t → rcEligible ext active U os t = true →
    rcFirst ext active U os F = some t
  | [], _, _, h, _ => by cases h
  | z::zs, t, hsub, hfull, ht => by
    cases hz : rcEligible full active U os z with
    | true =>
      have he : some z = some t := by simpa only [rcFirst, hz, reduceIte] using hfull
      have hzt := Option.some.inj he
      subst t
      simp only [rcFirst, ht, reduceIte]
    | false =>
      have htail : rcFirst full active U os zs = some t := by
        simpa only [rcFirst, hz, Bool.false_eq_true, reduceIte] using hfull
      cases he : rcEligible ext active U os z with
      | true =>
        have hh := hsub z (List.Mem.head zs) he
        rw [hz] at hh
        cases hh
      | false =>
        simp only [rcFirst, he, Bool.false_eq_true, reduceIte]
        exact tc_first_transport ext full active U os zs t
          (fun u hu => hsub u (List.mem_cons_of_mem z hu)) htail ht

/-! Constructive reachability semantics. A 0-only restriction is represented
by a free-coordinate mask; a non-free coordinate must be zero. -/
def tcCubeFits : List Bool → List Bool → Prop
  | [], [] => True
  | m::ms, b::bs => (b = true → m = true) ∧ tcCubeFits ms bs
  | _, _ => False

theorem tc_reach_semantics : ∀ rs mask,
    tcMatch (tcReachReq rs) mask = true ↔
      ∃ bs, tcCubeFits mask bs ∧ tcMatch rs bs = true
  | [], [] => by
    exact ⟨fun _ => ⟨[],True.intro,rfl⟩, fun _ => rfl⟩
  | [], m::ms => by
    constructor
    · intro h; cases h
    · rintro ⟨bs,hfit,hm⟩
      cases bs with
      | nil => exact False.elim hfit
      | cons b bs => cases hm
  | r::rs, [] => by
    constructor
    · intro h
      cases r with
      | none => cases h
      | some b => cases b <;> cases h
    · rintro ⟨bs,hfit,hm⟩
      cases bs with
      | nil => cases r with
        | none => cases hm
        | some b => cases b <;> cases hm
      | cons b bs => exact False.elim hfit
  | r::rs, m::ms => by
    have ih := tc_reach_semantics rs ms
    cases r with
    | none =>
      constructor
      · intro h
        obtain ⟨bs,hfit,hm⟩ := ih.mp h
        refine ⟨false::bs,⟨?_,hfit⟩,hm⟩
        intro hb; cases hb
      · rintro ⟨bs,hfit,hm⟩
        cases bs with
        | nil => exact False.elim hfit
        | cons b bs => exact ih.mpr ⟨bs,hfit.2,hm⟩
    | some b =>
      cases b with
      | false =>
        constructor
        · intro h
          obtain ⟨bs,hfit,hm⟩ := ih.mp h
          refine ⟨false::bs,⟨?_,hfit⟩,?_⟩
          · intro hb; cases hb
          · exact hm
        · rintro ⟨bs,hfit,hm⟩
          cases bs with
          | nil => exact False.elim hfit
          | cons b bs =>
            cases b with
            | false => exact ih.mpr ⟨bs,hfit.2,hm⟩
            | true => change false = true at hm; cases hm
      | true =>
        constructor
        · intro h
          cases m with
          | false => change false = true at h; cases h
          | true =>
            have hh : tcMatch (tcReachReq rs) ms = true := by
              exact h
            obtain ⟨bs,hfit,hm⟩ := ih.mp hh
            refine ⟨true::bs,⟨fun _ => rfl,hfit⟩,?_⟩
            exact hm
        · rintro ⟨bs,hfit,hm⟩
          cases bs with
          | nil => exact False.elim hfit
          | cons b bs =>
            cases b with
            | false => change false = true at hm; cases hm
            | true =>
              have he : m = true := hfit.1 rfl
              subst m
              have hh : tcMatch rs bs = true := hm
              have ht := ih.mpr ⟨bs,hfit.2,hh⟩
              exact ht

/-! Capture averaging: a deterministic witness requirement can depend on the
unrestricted world, but not on the subsequently sampled split. -/
def tcBoolMass (z o n : Nat) (P : List Bool → Bool) : Nat :=
  massSum (fun bs => if P bs then wordWeight (tcWeight z o) bs else 0)
    (finiteWords [false,true] n)

theorem tc_event_le (z o n : Nat) (rs : TCRequirements) (P : List Bool → Bool)
    (h : ∀ bs, bs ∈ finiteWords [false,true] n → tcMatch rs bs = true → P bs = true) :
    tcEventMass z o n rs ≤ tcBoolMass z o n P := by
  unfold tcEventMass tcBoolMass
  apply tcMass_mono
  intro bs hm
  cases he : tcMatch rs bs with
  | false => exact Nat.zero_le _
  | true => rw [h bs hm he]; exact Nat.le_refl _

theorem tc_capture_average {α : Type} (worlds : List α) (W : α → Nat)
    (bad : α → Bool) (req : α → TCRequirements) (captured : α → List Bool → Bool)
    (w s n : Nat)
    (hreq : ∀ x, x ∈ worlds → bad x = true →
      (req x).length = n ∧ tcOnes (req x) = s ∧ tcZeros (req x) ≤ w*s)
    (hreplay : ∀ x, x ∈ worlds → bad x = true → ∀ bs,
      bs ∈ finiteWords [false,true] n → tcMatch (req x) bs = true → captured x bs = true) :
    (w^(w*s)*(w+1)^n)*massSum (fun x => if bad x then W x else 0) worlds ≤
      (w+1)^((w+1)*s)*massSum (fun x => W x*tcBoolMass w 1 n (captured x)) worlds := by
  have hp : ∀ x, x ∈ worlds →
      (w^(w*s)*(w+1)^n)*(if bad x then W x else 0) ≤
      (w+1)^((w+1)*s)*(W x*tcBoolMass w 1 n (captured x)) := by
    intro x hx
    cases hb : bad x with
    | false =>
      change (w^(w*s)*(w+1)^n)*0 ≤ _
      rw [Nat.mul_zero]
      exact Nat.zero_le _
    | true =>
      obtain ⟨hl,hs,he⟩ := hreq x hx hb
      have h := tc_capture_lower w s (req x) hs he
      rw [hl] at h
      have hm := tc_event_le w 1 n (req x) (captured x) (hreplay x hx hb)
      have hh := Nat.le_trans h (Nat.mul_le_mul_left ((w+1)^((w+1)*s)) hm)
      simp only [reduceIte]
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_right (W x) hh
  have h := tcMass_mono _ _ worlds hp
  rw [massSum_scale, massSum_scale] at h
  exact h

#print axioms tcMass_mono
#print axioms tcMass_add
#print axioms tcExpand_bool
#print axioms tcWord_event_step
#print axioms tcFactor_sum
#print axioms tc_event_product
#print axioms tc_total_mass
#print axioms tc_counts
#print axioms tc_product_formula
#print axioms tc_pow_mono
#print axioms tc_capture_exact
#print axioms tc_capture_lower
#print axioms tc_reach_length
#print axioms tc_reach_product
#print axioms tc_reach_exact
#print axioms tc_aux_exact
#print axioms tc_reach_identity
#print axioms tc_reach_padded
#print axioms tc_union_cons
#print axioms tc_union_bound
#print axioms tc_union_disjoint
#print axioms tc_reachable_family
#print axioms tc_first_transport
#print axioms tc_reach_semantics
#print axioms tc_event_le
#print axioms tc_capture_average

end GlobalSingletonEncoding

/-! G2c2a: extract a concrete unrestricted trace and replay it after a split.
The full process sees every actual marker. It records only positive memory
and hits. The restricted process may additionally record failed probes.
The correspondence is equality of the known-address projection, not of
raw observation histories. No probabilistic or replay premise is assumed.
Role requirements are extracted before the split. The structural role
certificate is separate from its conversion to a coordinate-indexed mass event. -/
namespace GlobalSingletonEncoding

abbrev TC2Round := RCTerm × RCAddress
abbrev TC2Mask := Nat → Bool

def tc2Lookup : List Nat → Nat → Option Nat
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, r+1 => tc2Lookup xs r

theorem tc2_lookup_test (a : Nat) : ∀ xs r,
    markerTest r a xs = true ↔ tc2Lookup xs r = some a
  | [], r => by
    constructor
    · intro h; cases r <;> cases h
    · intro h; cases h
  | x::xs, 0 => by
    change markerEq x a = true ↔ some x = some a
    exact ⟨fun h => congrArg some (of_decide_eq_true h),
      fun h => decide_eq_true (Option.some.inj h)⟩
  | _::xs, r+1 => tc2_lookup_test a xs r

theorem tc2_lookup_bound : ∀ xs r a, tc2Lookup xs r = some a → r < xs.length
  | [], _, _, h => by cases h
  | _::xs, 0, _, _ => by simp only [List.length_cons]; omega
  | _::xs, r+1, a, h => by
    have hh := tc2_lookup_bound xs r a h
    simp only [List.length_cons]; omega

def tc2Split (xs : List Nat) (hide : TC2Mask) : RCExternal :=
  fun r => if hide r then none else tc2Lookup xs r

def tc2SameKnown (os hs : List MarkerObservation) : Prop :=
  ∀ r, rcKnownAddr r os = rcKnownAddr r hs

theorem tc2_known_append (r : Nat) : ∀ os hs,
    rcKnownAddr r (os++hs) =
      match rcKnownAddr r os with
      | some a => some a
      | none => rcKnownAddr r hs
  | [], _ => rfl
  | o::os, hs => by
    by_cases he : o.row = r ∧ o.hit = true
    · simp only [List.cons_append, rcKnownAddr, ite_eq_left he]
    · simp only [List.cons_append, rcKnownAddr, ite_eq_right he,
        tc2_known_append r os hs]

theorem tc2_known_miss (os : List MarkerObservation) (p : RCAddress) :
    tc2SameKnown (os++[⟨p.1,p.2,false⟩]) os := by
  intro r
  rw [tc2_known_append]
  cases h : rcKnownAddr r os with
  | some a => rfl
  | none => simp only [rcKnownAddr, Bool.false_eq_true, and_false, ite_false]

theorem tc2_known_snoc (os hs : List MarkerObservation) (o : MarkerObservation)
    (h : tc2SameKnown os hs) : tc2SameKnown (os++[o]) (hs++[o]) := by
  intro r
  rw [tc2_known_append, tc2_known_append, h r]

theorem tc2_clear_same (U : List RCAddress) (os hs : List MarkerObservation)
    (h : tc2SameKnown os hs) : ∀ ls, rcClear U os ls = rcClear U hs ls
  | [] => rfl
  | p::ps => by
    have hm : rcRemembered U os p = rcRemembered U hs p := by
      unfold rcRemembered; rw [h p.1]
    simp only [rcClear, hm, tc2_clear_same U os hs h ps]

theorem tc2_clear_tail (U : List RCAddress) (os : List MarkerObservation)
    (p : RCAddress) (ps : List RCAddress) (h : rcClear U os (p::ps) = true) :
    rcClear U os ps = true := by
  cases hb : rcRemembered U os p with
  | false => simpa only [rcClear,hb,Bool.false_eq_true,reduceIte] using h
  | true => simp only [rcClear,hb,reduceIte] at h; cases h

theorem tc2_and_spec (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp

theorem tc2_all_spec {α : Type} (P : α → Bool) : ∀ xs : List α,
    xs.all P = true ↔ ∀ x, x ∈ xs → P x = true
  | [] => by
    constructor
    · intro _ x hx; cases hx
    · intro _; rfl
  | x::xs => by
    change (P x && xs.all P) = true ↔ _
    rw [tc2_and_spec, tc2_all_spec P xs]
    constructor
    · rintro ⟨h1,h2⟩ y hy
      rcases List.mem_cons.mp hy with he | hm
      · rw [he]; exact h1
      · exact h2 y hm
    · intro h
      exact ⟨h x (List.Mem.head xs),fun y hy => h y (List.mem_cons_of_mem x hy)⟩

theorem tc2_eligible_spec (ext : RCExternal) (active : Nat → Bool)
    (U : List RCAddress) (os : List MarkerObservation) (t : RCTerm) :
    rcEligible ext active U os t = true ↔
      t.lowerOk = true ∧ (∀ p, p ∈ t.pos → rcPosOk ext active os p = true) ∧
      rcClear U os t.neg = true := by
  unfold rcEligible
  rw [tc2_and_spec, tc2_and_spec, tc2_all_spec]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem tc2_split_visible (xs : List Nat) (hide : TC2Mask)
    (os : List MarkerObservation) (r a : Nat) (hc : markerConsistent xs os)
    (hv : rcVisible (tc2Split xs hide) os r = some a) : tc2Lookup xs r = some a := by
  rcases rcVisible_sound (tc2Split xs hide) os xs r a hc hv with he | hk
  · cases hh : hide r with
    | false => simpa only [tc2Split,hh,Bool.false_eq_true,reduceIte] using he
    | true => simp only [tc2Split,hh,reduceIte] at he; cases he
  · exact (tc2_lookup_test a xs r).mp hk.2.2

theorem tc2_full_visible (xs : List Nat) (hs : List MarkerObservation) (r a : Nat)
    (hc : markerConsistent xs hs) (hv : rcVisible (tc2Lookup xs) hs r = some a) :
    tc2Lookup xs r = some a := by
  rcases rcVisible_sound (tc2Lookup xs) hs xs r a hc hv with he | hk
  · exact he
  · exact (tc2_lookup_test a xs r).mp hk.2.2

theorem tc2_eligible_subset (xs : List Nat) (hide : TC2Mask) (active : Nat → Bool)
    (U : List RCAddress) (os hs : List MarkerObservation) (t : RCTerm)
    (hc : markerConsistent xs os) (hm : tc2SameKnown os hs)
    (h : rcEligible (tc2Split xs hide) active U os t = true) :
    rcEligible (tc2Lookup xs) active U hs t = true := by
  obtain ⟨hl,hpos,hneg⟩ := (tc2_eligible_spec _ _ _ _ _).mp h
  apply (tc2_eligible_spec _ _ _ _ _).mpr
  refine ⟨hl,?_,?_⟩
  · intro p hp
    obtain ⟨ha,hv⟩ := (rcPosOk_spec _ _ _ _).mp (hpos p hp)
    have he := tc2_split_visible xs hide os p.1 p.2 hc hv
    exact (rcPosOk_spec _ _ _ _).mpr ⟨ha,by simp only [rcVisible,he]⟩
  · rw [← tc2_clear_same U os hs hm]; exact hneg

theorem tc2_eligible_retained (xs : List Nat) (hide : TC2Mask) (active : Nat → Bool)
    (U : List RCAddress) (os hs : List MarkerObservation) (t : RCTerm)
    (hc : markerConsistent xs hs) (hm : tc2SameKnown os hs)
    (h : rcEligible (tc2Lookup xs) active U hs t = true)
    (hvis : ∀ p, p ∈ t.pos → hide p.1 = false ∨ rcKnownAddr p.1 hs = some p.2) :
    rcEligible (tc2Split xs hide) active U os t = true := by
  obtain ⟨hl,hpos,hneg⟩ := (tc2_eligible_spec _ _ _ _ _).mp h
  apply (tc2_eligible_spec _ _ _ _ _).mpr
  refine ⟨hl,?_,?_⟩
  · intro p hp
    obtain ⟨ha,hv⟩ := (rcPosOk_spec _ _ _ _).mp (hpos p hp)
    have he := tc2_full_visible xs hs p.1 p.2 hc hv
    apply (rcPosOk_spec _ _ _ _).mpr
    refine ⟨ha,?_⟩
    cases hh : hide p.1 with
    | false => simp only [rcVisible,tc2Split,hh,Bool.false_eq_true,reduceIte,he]
    | true =>
      have hk : rcKnownAddr p.1 hs = some p.2 := by
        rcases hvis p hp with hf | hk
        · rw [hh] at hf; cases hf
        · exact hk
      simp only [rcVisible,tc2Split,hh,reduceIte,hm p.1,hk]
  · rw [tc2_clear_same U os hs hm]; exact hneg

/-- Transfer first-term selection between *different* consistent histories.
The restricted history may contain additional failed probes. -/
theorem tc2_first_replay (xs : List Nat) (hide : TC2Mask) (active : Nat → Bool)
    (U : List RCAddress) (os hs : List MarkerObservation)
    (hc : markerConsistent xs os) (hd : markerConsistent xs hs)
    (hm : tc2SameKnown os hs) : ∀ F t,
    rcFirst (tc2Lookup xs) active U hs F = some t →
    (∀ p, p ∈ t.pos → hide p.1 = false ∨ rcKnownAddr p.1 hs = some p.2) →
    rcFirst (tc2Split xs hide) active U os F = some t
  | [], _, h, _ => by cases h
  | z::zs, t, h, hvis => by
    cases he : rcEligible (tc2Lookup xs) active U hs z with
    | true =>
      have hh : some z = some t := by simpa only [rcFirst,he,reduceIte] using h
      have hz := Option.some.inj hh
      subst t
      have hr := tc2_eligible_retained xs hide active U os hs z hd hm he hvis
      simp only [rcFirst,hr,reduceIte]
    | false =>
      have ht : rcFirst (tc2Lookup xs) active U hs zs = some t := by
        simpa only [rcFirst,he,Bool.false_eq_true,reduceIte] using h
      have hr : rcEligible (tc2Split xs hide) active U os z = false := by
        cases hb : rcEligible (tc2Split xs hide) active U os z with
        | false => rfl
        | true =>
          have hh := tc2_eligible_subset xs hide active U os hs z hc hm hb
          rw [he] at hh; cases hh
      simp only [rcFirst,hr,Bool.false_eq_true,reduceIte]
      exact tc2_first_replay xs hide active U os hs hc hd hm zs t ht hvis

/-! Actual first-blocker semantics: scan in order, inspect the full world,
without any split or hypothetical transcript. -/
def tc2Actual (xs : List Nat) (active : Nat → Bool) (p : RCAddress) : Bool :=
  active p.1 && markerTest p.1 p.2 xs

def tc2Blocker (xs : List Nat) (active : Nat → Bool) : List RCAddress → Option RCAddress
  | [] => none
  | p::ps => if tc2Actual xs active p then some p else tc2Blocker xs active ps

theorem tc2_actual_spec (xs : List Nat) (active : Nat → Bool) (p : RCAddress) :
    tc2Actual xs active p = true ↔ active p.1 = true ∧ markerTest p.1 p.2 xs = true := by
  unfold tc2Actual; rw [tc2_and_spec]

theorem tc2_blocker_member (xs : List Nat) (active : Nat → Bool) : ∀ ls p,
    tc2Blocker xs active ls = some p → p ∈ ls ∧ tc2Actual xs active p = true
  | [], _, h => by cases h
  | z::zs, p, h => by
    cases he : tc2Actual xs active z with
    | true =>
      have hh : some z = some p := by simpa only [tc2Blocker,he,reduceIte] using h
      have hz := Option.some.inj hh
      subst p; exact ⟨List.Mem.head zs,he⟩
    | false =>
      have ht : tc2Blocker xs active zs = some p := by
        simpa only [tc2Blocker,he,Bool.false_eq_true,reduceIte] using h
      have hh := tc2_blocker_member xs active zs p ht
      exact ⟨List.mem_cons_of_mem z hh.1,hh.2⟩

/-- A non-blocking address can never abort the restricted scan. -/
theorem tc2_false_action (xs : List Nat) (hide : TC2Mask) (active : Nat → Bool)
    (os : List MarkerObservation) (p : RCAddress)
    (h : tc2Actual xs active p = false) :
    rcWorldAction xs.length (tc2Split xs hide) active xs os p = .skip ∨
      (rcWorldAction xs.length (tc2Split xs hide) active xs os p = .ask ∧
        markerTest p.1 p.2 xs = false) := by
  cases ha : active p.1 with
  | false =>
    exact Or.inl (by simp only [rcWorldAction,ha,Bool.false_eq_true,reduceIte])
  | true =>
    have ht : markerTest p.1 p.2 xs = false := by
      simpa only [tc2Actual,ha,Bool.true_and] using h
    cases he : tc2Split xs hide p.1 with
    | some a =>
      have hl : tc2Lookup xs p.1 = some a := by
        cases hh : hide p.1 with
        | false => simpa only [tc2Split,hh,Bool.false_eq_true,reduceIte] using he
        | true => simp only [tc2Split,hh,reduceIte] at he; cases he
      have hn : a ≠ p.2 := by
        intro eq; subst a
        have hh := (tc2_lookup_test p.2 xs p.1).mpr hl
        rw [ht] at hh; cases hh
      exact Or.inl (by simp only [rcWorldAction,ha,reduceIte,he,ite_eq_right hn])
    | none =>
      cases hk : rcKnownAddr p.1 os with
      | some a => exact Or.inl (by simp only [rcWorldAction,ha,reduceIte,he,hk,ht,Bool.false_eq_true])
      | none =>
        by_cases hr : p.1 < xs.length
        · exact Or.inr ⟨by simp only [rcWorldAction,ha,reduceIte,he,hk,ite_eq_left hr],ht⟩
        · exact Or.inl (by simp only [rcWorldAction,ha,reduceIte,he,hk,ite_eq_right hr])

/-- If a hidden true blocker occurs in a clear term, it must be a fresh ask. -/
theorem tc2_true_action (xs : List Nat) (hide : TC2Mask) (active : Nat → Bool)
    (U : List RCAddress) (os : List MarkerObservation) (p : RCAddress) (ls : List RCAddress)
    (hc : markerConsistent xs os) (hh : hide p.1 = true)
    (hp : p ∈ ls) (hclear : rcClear U os ls = true) (h : tc2Actual xs active p = true) :
    rcWorldAction xs.length (tc2Split xs hide) active xs os p = .ask ∧
      markerTest p.1 p.2 xs = true := by
  obtain ⟨ha,ht⟩ := (tc2_actual_spec xs active p).mp h
  have hbound := tc2_lookup_bound xs p.1 p.2 ((tc2_lookup_test p.2 xs p.1).mp ht)
  have hn : rcKnownAddr p.1 os = none := by
    cases hk : rcKnownAddr p.1 os with
    | none => rfl
    | some a =>
      have he := rcTest_known p.1 a p.2 xs (rcKnown_sound p.1 a xs os hc hk)
      rw [ht] at he
      have eq : a = p.2 := of_decide_eq_true he.symm
      rw [eq] at hk
      exact False.elim (rcClear_not_known U os ls p hclear hp hk)
  refine ⟨?_,ht⟩
  simp only [rcWorldAction,ha,reduceIte,tc2Split,hh,hn,ite_eq_left hbound]

/-- An ordered negative scan reaches exactly the first actual blocker if
that blocker is hidden. Failed probes are retained and proved inert for
known-address memory. `next` is the actual continuation in rcWorld. -/
theorem tc2_scan_replay (xs : List Nat) (hide : TC2Mask) (active : Nat → Bool)
    (U : List RCAddress) (next : List MarkerObservation → Bool) : ∀ ls os p,
    markerConsistent xs os → rcClear U os ls = true →
    tc2Blocker xs active ls = some p → hide p.1 = true →
    ∃ out, markerConsistent xs out ∧ tc2SameKnown out (os++[⟨p.1,p.2,true⟩]) ∧
      rcScanWorld xs.length (tc2Split xs hide) active xs next ls os = next out
  | [], _, _, _, _, h, _ => by cases h
  | z::zs, os, p, hc, hclear, hb, hh => by
    cases ht : tc2Actual xs active z with
    | true =>
      have he : some z = some p := by simpa only [tc2Blocker,ht,reduceIte] using hb
      have hz := Option.some.inj he
      subst p
      obtain ⟨ha,hm⟩ := tc2_true_action xs hide active U os z (z::zs) hc hh (List.Mem.head zs) hclear ht
      refine ⟨os++[⟨z.1,z.2,true⟩],rcConsistent_snoc xs _ os hc hm,fun _ => rfl,?_⟩
      simp only [rcScanWorld,ha,hm,reduceIte]
    | false =>
      have htail : tc2Blocker xs active zs = some p := by
        simpa only [tc2Blocker,ht,Bool.false_eq_true,reduceIte] using hb
      have hct := tc2_clear_tail U os z zs hclear
      rcases tc2_false_action xs hide active os z ht with ha | ⟨ha,hn⟩
      · obtain ⟨out,ho,hk,hr⟩ := tc2_scan_replay xs hide active U next zs os p hc hct htail hh
        exact ⟨out,ho,hk,by simpa only [rcScanWorld,ha] using hr⟩
      · let os' := os++[⟨z.1,z.2,false⟩]
        have hcons : markerConsistent xs os' := rcConsistent_snoc xs _ os hc hn
        have hs : tc2SameKnown os' os := tc2_known_miss os z
        have hclear' : rcClear U os' zs = true := by rw [tc2_clear_same U os' os hs]; exact hct
        obtain ⟨out,ho,hk,hr⟩ := tc2_scan_replay xs hide active U next zs os' p hcons hclear' htail hh
        refine ⟨out,ho,?_,?_⟩
        · intro r
          exact (hk r).trans (tc2_known_snoc os' os ⟨p.1,p.2,true⟩ hs r)
        · simpa only [rcScanWorld,ha,hn,Bool.false_eq_true,reduceIte] using hr

/-! Full trace is computed before the split. A run of s blocking rounds
returns exactly s (selected term, first actual blocker) records. -/
def tc2FullTrace (xs : List Nat) (active : Nat → Bool) (F : List RCTerm) :
    Nat → List RCAddress → List MarkerObservation → Option (List TC2Round)
  | 0, _, _ => some []
  | s+1, U, hs =>
    match rcFirst (tc2Lookup xs) active U hs F with
    | none => none
    | some t =>
      match tc2Blocker xs active t.neg with
      | none => none
      | some p => (tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩])).map
          (fun rest => (t,p)::rest)

theorem tc2_trace_length (xs : List Nat) (active : Nat → Bool) (F : List RCTerm) : ∀ s U hs tr,
    tc2FullTrace xs active F s U hs = some tr → tr.length = s
  | 0, _, _, tr, h => by
    have he : [] = tr := Option.some.inj h
    subst tr; rfl
  | s+1, U, hs, tr, h => by
    cases hf : rcFirst (tc2Lookup xs) active U hs F with
    | none => simp only [tc2FullTrace,hf] at h; cases h
    | some t =>
      cases hb : tc2Blocker xs active t.neg with
      | none => simp only [tc2FullTrace,hf,hb] at h; cases h
      | some p =>
        cases hr : tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) with
        | none => simp only [tc2FullTrace,hf,hb,hr,Option.map] at h; cases h
        | some rest =>
          have he : (t,p)::rest = tr := by
            apply Option.some.inj
            simpa only [tc2FullTrace,hf,hb,hr,Option.map] using h
          subst tr
          simp only [List.length_cons,tc2_trace_length xs active F s _ _ rest hr]

/-- Extract the requirements independently of the split. For a positive
literal, only the absence of prior successful discovery requires a public
row. Repetitions are retained in this list, not counted as distinct roles. -/
def tc2PositiveReq (hs : List MarkerObservation) : List RCAddress → List (Nat × Bool)
  | [] => []
  | p::ps => if rcKnownAddr p.1 hs = some p.2 then tc2PositiveReq hs ps
    else (p.1,false)::tc2PositiveReq hs ps

def tc2RoleReq : List MarkerObservation → List TC2Round → List (Nat × Bool)
  | _, [] => []
  | hs, (t,p)::tr => (p.1,true)::(tc2PositiveReq hs t.pos ++
      tc2RoleReq (hs++[⟨p.1,p.2,true⟩]) tr)

def tc2MaskFits (hide : TC2Mask) (req : List (Nat × Bool)) : Prop :=
  ∀ rb, rb ∈ req → hide rb.1 = rb.2

theorem tc2_positive_requirements (hs : List MarkerObservation) (hide : TC2Mask) : ∀ ps,
    tc2MaskFits hide (tc2PositiveReq hs ps) → ∀ p, p ∈ ps →
      hide p.1 = false ∨ rcKnownAddr p.1 hs = some p.2
  | [], _, _, hp => by cases hp
  | z::zs, h, p, hp => by
    by_cases hk : rcKnownAddr z.1 hs = some z.2
    · rcases List.mem_cons.mp hp with he | hm
      · subst p; exact Or.inr hk
      · apply tc2_positive_requirements hs hide zs _ p hm
        intro rb hr
        exact h rb (by simpa only [tc2PositiveReq,ite_eq_left hk] using hr)
    · rcases List.mem_cons.mp hp with he | hm
      · subst p
        apply Or.inl
        exact h (z.1,false) (by simp only [tc2PositiveReq,ite_eq_right hk,List.mem_cons]; exact Or.inl True.intro)
      · apply tc2_positive_requirements hs hide zs _ p hm
        intro rb hr
        exact h rb (by simp only [tc2PositiveReq,ite_eq_right hk,List.mem_cons]; exact Or.inr hr)

theorem tc2_role_head (hs : List MarkerObservation) (hide : TC2Mask) (t : RCTerm)
    (p : RCAddress) (tr : List TC2Round) (h : tc2MaskFits hide (tc2RoleReq hs ((t,p)::tr))) :
    hide p.1 = true ∧ (∀ z, z ∈ t.pos → hide z.1 = false ∨ rcKnownAddr z.1 hs = some z.2) ∧
      tc2MaskFits hide (tc2RoleReq (hs++[⟨p.1,p.2,true⟩]) tr) := by
  refine ⟨h (p.1,true) (List.Mem.head _),?_,?_⟩
  · apply tc2_positive_requirements hs hide t.pos
    intro rb hr
    exact h rb (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hr)))
  · intro rb hr
    exact h rb (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hr)))

/-- Concrete multi-round replay. All mask constraints are obtained from the
actual unrestricted trace. No per-round selection or replay oracle is passed. -/
theorem tc2_concrete_replay (xs : List Nat) (hide : TC2Mask) (active : Nat → Bool) (F : List RCTerm) :
    ∀ s U os hs tr, markerConsistent xs os → markerConsistent xs hs → tc2SameKnown os hs →
    tc2FullTrace xs active F s U hs = some tr → tc2MaskFits hide (tc2RoleReq hs tr) →
    rcWorld xs.length (tc2Split xs hide) active F xs s U os = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | s+1, U, os, hs, tr, hc, hd, hm, htrace, hmask => by
    cases hf : rcFirst (tc2Lookup xs) active U hs F with
    | none => simp only [tc2FullTrace,hf] at htrace; cases htrace
    | some t =>
      cases hb : tc2Blocker xs active t.neg with
      | none => simp only [tc2FullTrace,hf,hb] at htrace; cases htrace
      | some p =>
        let hs' := hs++[⟨p.1,p.2,true⟩]
        cases hr : tc2FullTrace xs active F s (t.pos++U) hs' with
        | none =>
          have hr' : tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) = none := hr
          simp only [tc2FullTrace,hf,hb,hr',Option.map] at htrace; cases htrace
        | some rest =>
          have hr' : tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) = some rest := hr
          have he : (t,p)::rest = tr := by
            apply Option.some.inj
            simpa only [tc2FullTrace,hf,hb,hr',Option.map] using htrace
          subst tr
          obtain ⟨hh,hvis,hnext⟩ := tc2_role_head hs hide t p rest hmask
          have hsel := tc2_first_replay xs hide active U os hs hc hd hm F t hf hvis
          have hclear := rcEligible_clear _ _ _ _ _ (rcFirst_member _ _ _ _ F t hsel).2
          let next := fun out => rcWorld xs.length (tc2Split xs hide) active F xs s (t.pos++U) out
          obtain ⟨out,ho,hk,hscan⟩ := tc2_scan_replay xs hide active U next t.neg os p hc hclear hb hh
          have ht := (tc2_actual_spec xs active p).mp (tc2_blocker_member xs active t.neg p hb).2
          have hd' : markerConsistent xs hs' := rcConsistent_snoc xs _ hs hd ht.2
          have hm' : tc2SameKnown out hs' := fun r => (hk r).trans (tc2_known_snoc os hs ⟨p.1,p.2,true⟩ hm r)
          have hrec : next out = true := tc2_concrete_replay xs hide active F s (t.pos++U) out hs' rest ho hd' hm' hr hnext
          simp only [rcWorld,hsel]
          exact hscan.trans hrec

/-- From the empty initial state, the extracted trace can be used without
supplying any observation invariant. -/
theorem tc2_capture_replays (xs : List Nat) (hide : TC2Mask) (active : Nat → Bool)
    (F : List RCTerm) (s : Nat) (tr : List TC2Round)
    (htrace : tc2FullTrace xs active F s [] [] = some tr)
    (hmask : tc2MaskFits hide (tc2RoleReq [] tr)) :
    rcWorld xs.length (tc2Split xs hide) active F xs s [] [] = true :=
  tc2_concrete_replay xs hide active F s [] [] [] tr True.intro True.intro (fun _ => rfl) htrace hmask

/-! Role extraction and disjointness. A trace is not an arbitrary list:
its terms are chosen by tc2FullTrace from the full world. -/
def tc2BlockRows (tr : List TC2Round) : List Nat := tr.map (fun z => z.2.1)

def tc2TrueMemory (xs : List Nat) (active : Nat → Bool) (U : List RCAddress) : Prop :=
  ∀ p, p ∈ U → tc2Actual xs active p = true

def tc2Normalized (F : List RCTerm) : Prop :=
  ∀ t, t ∈ F → ∀ p, p ∈ t.pos → ∀ z, z ∈ t.neg → p.1 ≠ z.1

theorem tc2_positive_actual (xs : List Nat) (active : Nat → Bool) (U : List RCAddress)
    (hs : List MarkerObservation) (t : RCTerm) (hc : markerConsistent xs hs)
    (he : rcEligible (tc2Lookup xs) active U hs t = true) :
    tc2TrueMemory xs active t.pos := by
  intro p hp
  have h := (tc2_eligible_spec _ _ _ _ _).mp he
  obtain ⟨ha,hv⟩ := (rcPosOk_spec _ _ _ _).mp (h.2.1 p hp)
  apply (tc2_actual_spec xs active p).mpr
  exact ⟨ha,(tc2_lookup_test p.2 xs p.1).mpr (tc2_full_visible xs hs p.1 p.2 hc hv)⟩

theorem tc2_clear_absent (U : List RCAddress) (os : List MarkerObservation) : ∀ ls p,
    rcClear U os ls = true → p ∈ ls → rcRemembered U os p = false
  | [], _, _, hm => by cases hm
  | z::zs, p, h, hm => by
    cases he : rcRemembered U os z with
    | true => simp only [rcClear,he,reduceIte] at h; cases h
    | false =>
      rcases List.mem_cons.mp hm with eq | ht
      · subst p; exact he
      · exact tc2_clear_absent U os zs p (tc2_clear_tail U os z zs h) ht

theorem tc2_actual_same_row (xs : List Nat) (active : Nat → Bool) (p z : RCAddress)
    (hp : tc2Actual xs active p = true) (hz : tc2Actual xs active z = true)
    (hr : z.1 = p.1) : z = p := by
  have h1 := (tc2_lookup_test p.2 xs p.1).mp ((tc2_actual_spec xs active p).mp hp).2
  have h2 := (tc2_lookup_test z.2 xs z.1).mp ((tc2_actual_spec xs active z).mp hz).2
  rw [hr,h1] at h2
  have ha := Option.some.inj h2
  exact Prod.ext hr ha.symm

theorem tc2_known_none_of_actual (xs : List Nat) (active : Nat → Bool)
    (os : List MarkerObservation) (p : RCAddress) (hc : markerConsistent xs os)
    (hp : tc2Actual xs active p = true) (hn : rcKnownAddr p.1 os ≠ some p.2) :
    rcKnownAddr p.1 os = none := by
  cases hk : rcKnownAddr p.1 os with
  | none => rfl
  | some a =>
    have ht := rcKnown_sound p.1 a xs os hc hk
    have he := rcTest_known p.1 a p.2 xs ht
    rw [((tc2_actual_spec xs active p).mp hp).2] at he
    have eq : a = p.2 := of_decide_eq_true he.symm
    rw [eq] at hk
    exact False.elim (hn hk)

theorem tc2_fresh_blocker (xs : List Nat) (active : Nat → Bool) (U ls : List RCAddress)
    (hs : List MarkerObservation) (p : RCAddress) (hc : markerConsistent xs hs)
    (hmem : tc2TrueMemory xs active U) (hclear : rcClear U hs ls = true)
    (hm : p ∈ ls) (hp : tc2Actual xs active p = true) :
    rcKnownAddr p.1 hs = none ∧ ∀ z, z ∈ U → z.1 ≠ p.1 := by
  refine ⟨tc2_known_none_of_actual xs active hs p hc hp (rcClear_not_known U hs ls p hclear hm),?_⟩
  intro z hz eq
  have he := tc2_actual_same_row xs active p z hp (hmem z hz) eq
  have hr := (rcRemembered_spec U hs xs p hc).mpr (Or.inl (he ▸ hz))
  rw [tc2_clear_absent U hs ls p hclear hm] at hr
  cases hr

theorem tc2_known_hit (hs : List MarkerObservation) (p : RCAddress)
    (hn : rcKnownAddr p.1 hs = none) :
    rcKnownAddr p.1 (hs++[⟨p.1,p.2,true⟩]) = some p.2 := by
  rw [tc2_known_append,hn]
  change (if p.1 = p.1 ∧ true = true then some p.2 else none) = some p.2
  exact ite_eq_left ⟨rfl,rfl⟩

theorem tc2_known_none_before (hs : List MarkerObservation) (o : MarkerObservation) (r : Nat)
    (h : rcKnownAddr r (hs++[o]) = none) : rcKnownAddr r hs = none := by
  cases hk : rcKnownAddr r hs with
  | none => rfl
  | some a =>
    have hh := tc2_known_append r hs [o]
    rw [hk,h] at hh
    cases hh

theorem tc2_positive_req_member (hs : List MarkerObservation) : ∀ ps rb,
    rb ∈ tc2PositiveReq hs ps → rb.2 = false ∧
      ∃ p, p ∈ ps ∧ p.1 = rb.1 ∧ rcKnownAddr p.1 hs ≠ some p.2
  | [], _, h => by cases h
  | p::ps, rb, h => by
    by_cases hk : rcKnownAddr p.1 hs = some p.2
    · have ht : rb ∈ tc2PositiveReq hs ps := by simpa only [tc2PositiveReq,ite_eq_left hk] using h
      obtain ⟨hb,z,hz,he,hn⟩ := tc2_positive_req_member hs ps rb ht
      exact ⟨hb,z,List.mem_cons_of_mem _ hz,he,hn⟩
    · have hh : rb ∈ (p.1,false)::tc2PositiveReq hs ps := by
        simpa only [tc2PositiveReq,ite_eq_right hk] using h
      rcases List.mem_cons.mp hh with he | ht
      · subst rb; exact ⟨rfl,p,List.Mem.head ps,rfl,hk⟩
      · obtain ⟨hb,z,hz,he,hn⟩ := tc2_positive_req_member hs ps rb ht
        exact ⟨hb,z,List.mem_cons_of_mem _ hz,he,hn⟩

theorem tc2_role_true (hs : List MarkerObservation) : ∀ tr r,
    (r,true) ∈ tc2RoleReq hs tr ↔ r ∈ tc2BlockRows tr
  | [], _ => by
    constructor <;> intro h <;> cases h
  | (t,p)::tr, r => by
    change (r,true) ∈ (p.1,true)::(tc2PositiveReq hs t.pos ++
      tc2RoleReq (hs++[⟨p.1,p.2,true⟩]) tr) ↔ r ∈ p.1::tc2BlockRows tr
    rw [List.mem_cons,List.mem_append,List.mem_cons]
    constructor
    · intro h
      rcases h with he | hp | ht
      · exact Or.inl (congrArg Prod.fst he)
      · have hh := (tc2_positive_req_member hs t.pos (r,true) hp).1
        cases hh
      · exact Or.inr ((tc2_role_true (hs++[⟨p.1,p.2,true⟩]) tr r).mp ht)
    · intro h
      rcases h with he | ht
      · subst r; exact Or.inl rfl
      · exact Or.inr (Or.inr ((tc2_role_true (hs++[⟨p.1,p.2,true⟩]) tr r).mpr ht))

theorem tc2_role_false (hs : List MarkerObservation) (t : RCTerm) (p : RCAddress)
    (tr : List TC2Round) (r : Nat) :
    (r,false) ∈ tc2RoleReq hs ((t,p)::tr) →
      (r,false) ∈ tc2PositiveReq hs t.pos ∨ (r,false) ∈ tc2RoleReq (hs++[⟨p.1,p.2,true⟩]) tr := by
  intro h
  change (r,false) ∈ (p.1,true)::(tc2PositiveReq hs t.pos ++
    tc2RoleReq (hs++[⟨p.1,p.2,true⟩]) tr) at h
  rcases List.mem_cons.mp h with he | hm
  · have hh := congrArg Prod.snd he; cases hh
  · exact List.mem_append.mp hm

/-- A full run induces a consistent role certificate. In particular all
blockers are distinct and no role can require the same row both hidden
and external. Row-sign normalization is a genuine structural premise. -/
theorem tc2_roles_valid (xs : List Nat) (active : Nat → Bool) (F : List RCTerm)
    (hn : tc2Normalized F) : ∀ s U hs tr,
    markerConsistent xs hs → tc2TrueMemory xs active U →
    tc2FullTrace xs active F s U hs = some tr →
    (tc2BlockRows tr).Nodup ∧
    (∀ r, r ∈ tc2BlockRows tr → rcKnownAddr r hs = none ∧ ∀ p, p ∈ U → p.1 ≠ r) ∧
    (∀ r, (r,false) ∈ tc2RoleReq hs tr → rcKnownAddr r hs = none) ∧
    (∀ r, r ∈ tc2BlockRows tr → (r,false) ∉ tc2RoleReq hs tr)
  | 0, _, _, tr, _, _, h => by
    have he : [] = tr := Option.some.inj h
    subst tr
    refine ⟨by simp [tc2BlockRows],?_,?_,?_⟩
    · intro r hr; cases hr
    · intro r hr; cases hr
    · intro r hr; cases hr
  | s+1, U, hs, tr, hc, hu, h => by
    cases hf : rcFirst (tc2Lookup xs) active U hs F with
    | none => simp only [tc2FullTrace,hf] at h; cases h
    | some t =>
      cases hb : tc2Blocker xs active t.neg with
      | none => simp only [tc2FullTrace,hf,hb] at h; cases h
      | some p =>
        let hs' := hs++[⟨p.1,p.2,true⟩]
        cases hr : tc2FullTrace xs active F s (t.pos++U) hs' with
        | none =>
          have hr' : tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) = none := hr
          simp only [tc2FullTrace,hf,hb,hr',Option.map] at h; cases h
        | some rest =>
          have hr' : tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) = some rest := hr
          have he : (t,p)::rest = tr := by
            apply Option.some.inj
            simpa only [tc2FullTrace,hf,hb,hr',Option.map] using h
          subst tr
          have hselt := rcFirst_member _ _ _ _ F t hf
          have htpos := tc2_positive_actual xs active U hs t hc hselt.2
          have hp := tc2_blocker_member xs active t.neg p hb
          have hclear := rcEligible_clear _ _ _ _ _ hselt.2
          have hfresh := tc2_fresh_blocker xs active U t.neg hs p hc hu hclear hp.1 hp.2
          have hknown : rcKnownAddr p.1 hs' = some p.2 := tc2_known_hit hs p hfresh.1
          have hc' : markerConsistent xs hs' := rcConsistent_snoc xs _ hs hc ((tc2_actual_spec xs active p).mp hp.2).2
          have hu' : tc2TrueMemory xs active (t.pos++U) := by
            intro z hz
            rcases List.mem_append.mp hz with hl | ht
            · exact htpos z hl
            · exact hu z ht
          obtain ⟨hnd,hnew,hfalse,hdis⟩ := tc2_roles_valid xs active F hn s (t.pos++U) hs' rest hc' hu' hr
          have hnot : p.1 ∉ tc2BlockRows rest := by
            intro hm
            have hh := (hnew p.1 hm).1
            rw [hknown] at hh; cases hh
          have hposNone : ∀ r, (r,false) ∈ tc2PositiveReq hs t.pos → rcKnownAddr r hs = none := by
            intro r hm
            obtain ⟨_,z,hz,he,hn⟩ := tc2_positive_req_member hs t.pos (r,false) hm
            change z.1 = r at he
            rw [← he]
            exact tc2_known_none_of_actual xs active hs z hc (htpos z hz) hn
          refine ⟨?_,?_,?_,?_⟩
          · change (p.1::tc2BlockRows rest).Nodup
            exact List.nodup_cons.mpr ⟨hnot,hnd⟩
          · intro r hm
            change r ∈ p.1::tc2BlockRows rest at hm
            rcases List.mem_cons.mp hm with he | ht
            · subst r; exact hfresh
            · have hh := hnew r ht
              exact ⟨tc2_known_none_before hs ⟨p.1,p.2,true⟩ r hh.1,
                fun z hz => hh.2 z (List.mem_append.mpr (Or.inr hz))⟩
          · intro r hm
            rcases tc2_role_false hs t p rest r hm with hp | ht
            · exact hposNone r hp
            · exact tc2_known_none_before hs ⟨p.1,p.2,true⟩ r (hfalse r ht)
          · intro r hm hfals
            change r ∈ p.1::tc2BlockRows rest at hm
            rcases tc2_role_false hs t p rest r hfals with hpos | htail
            · obtain ⟨_,z,hz,he,_⟩ := tc2_positive_req_member hs t.pos (r,false) hpos
              change z.1 = r at he
              rcases List.mem_cons.mp hm with eq | ht
              · exact hn t hselt.1 z hz p hp.1 (he.trans eq)
              · exact (hnew r ht).2 z (List.mem_append.mpr (Or.inl hz)) he
            · rcases List.mem_cons.mp hm with eq | ht
              · subst r
                have hh := hfalse p.1 htail
                rw [hknown] at hh; cases hh
              · exact hdis r ht htail

def tc2FalseCount : List (Nat × Bool) → Nat
  | [] => 0
  | p::ps => (if p.2 then 0 else 1)+tc2FalseCount ps

theorem tc2_false_append : ∀ xs ys, tc2FalseCount (xs++ys) = tc2FalseCount xs + tc2FalseCount ys
  | [], _ => by simp only [List.nil_append,tc2FalseCount,Nat.zero_add]
  | x::xs, ys => by
    simp only [List.cons_append,tc2FalseCount,tc2_false_append xs ys,Nat.add_assoc]

theorem tc2_positive_count (hs : List MarkerObservation) : ∀ ps,
    tc2FalseCount (tc2PositiveReq hs ps) ≤ ps.length
  | [] => Nat.le_refl 0
  | p::ps => by
    have h := tc2_positive_count hs ps
    by_cases hk : rcKnownAddr p.1 hs = some p.2
    · rw [tc2PositiveReq,ite_eq_left hk,List.length_cons]
      exact Nat.le_trans h (Nat.le_succ _)
    · simp only [tc2PositiveReq,ite_eq_right hk,tc2FalseCount,Bool.false_eq_true,reduceIte,List.length_cons] <;> omega

theorem tc2_external_count (xs : List Nat) (active : Nat → Bool) (F : List RCTerm) (w : Nat)
    (hw : ∀ t, t ∈ F → t.pos.length ≤ w) : ∀ s U hs tr,
    tc2FullTrace xs active F s U hs = some tr → tc2FalseCount (tc2RoleReq hs tr) ≤ w*s
  | 0, _, _, tr, h => by
    have he : [] = tr := Option.some.inj h
    subst tr; simp only [tc2RoleReq,tc2FalseCount,Nat.mul_zero,Nat.le_refl]
  | s+1, U, hs, tr, h => by
    cases hf : rcFirst (tc2Lookup xs) active U hs F with
    | none => simp only [tc2FullTrace,hf] at h; cases h
    | some t =>
      cases hb : tc2Blocker xs active t.neg with
      | none => simp only [tc2FullTrace,hf,hb] at h; cases h
      | some p =>
        cases hr : tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) with
        | none => simp only [tc2FullTrace,hf,hb,hr,Option.map] at h; cases h
        | some rest =>
          have he : (t,p)::rest = tr := by
            apply Option.some.inj
            simpa only [tc2FullTrace,hf,hb,hr,Option.map] using h
          subst tr
          have h1 := Nat.le_trans (tc2_positive_count hs t.pos) (hw t (rcFirst_member _ _ _ _ F t hf).1)
          have h2 := tc2_external_count xs active F w hw s _ _ rest hr
          simp only [tc2RoleReq,tc2FalseCount,reduceIte,Nat.zero_add,tc2_false_append,Nat.mul_succ]
          omega

/-- A canonical split exists for every successful normalized unrestricted
trace. It hides exactly the blocker rows, and no other row. This is a
structural existence result, not yet the probability mass estimate. -/
def tc2CanonicalMask (tr : List TC2Round) : TC2Mask :=
  fun r => decide (r ∈ tc2BlockRows tr)

theorem tc2_canonical_fits (xs : List Nat) (active : Nat → Bool) (F : List RCTerm)
    (hn : tc2Normalized F) (s : Nat) (tr : List TC2Round)
    (htrace : tc2FullTrace xs active F s [] [] = some tr) :
    tc2MaskFits (tc2CanonicalMask tr) (tc2RoleReq [] tr) := by
  have h := tc2_roles_valid xs active F hn s [] [] tr True.intro (fun _ hp => False.elim (by cases hp)) htrace
  intro rb hm
  rcases rb with ⟨r,b⟩
  cases b with
  | true =>
    unfold tc2CanonicalMask
    exact decide_eq_true ((tc2_role_true [] tr r).mp hm)
  | false =>
    unfold tc2CanonicalMask
    have hnot : r ∉ tc2BlockRows tr := fun hr => h.2.2.2 r hr hm
    exact decide_eq_false hnot

theorem tc2_canonical_capture (xs : List Nat) (active : Nat → Bool) (F : List RCTerm)
    (hn : tc2Normalized F) (s : Nat) (tr : List TC2Round)
    (htrace : tc2FullTrace xs active F s [] [] = some tr) :
    rcWorld xs.length (tc2Split xs (tc2CanonicalMask tr)) active F xs s [] [] = true :=
  tc2_capture_replays xs (tc2CanonicalMask tr) active F s tr htrace
    (tc2_canonical_fits xs active F hn s tr htrace)

/-- Every extracted role is a real row of the finite full world. -/
theorem tc2_roles_in_range (xs : List Nat) (active : Nat → Bool) (F : List RCTerm) : ∀ s U hs tr,
    markerConsistent xs hs → tc2FullTrace xs active F s U hs = some tr →
    ∀ rb, rb ∈ tc2RoleReq hs tr → rb.1 < xs.length
  | 0, _, _, tr, _, h, rb, hm => by
    have he : [] = tr := Option.some.inj h
    subst tr
    change rb ∈ ([] : List (Nat × Bool)) at hm
    cases hm
  | s+1, U, hs, tr, hc, h, rb, hm => by
    cases hf : rcFirst (tc2Lookup xs) active U hs F with
    | none => simp only [tc2FullTrace,hf] at h; cases h
    | some t =>
      cases hb : tc2Blocker xs active t.neg with
      | none => simp only [tc2FullTrace,hf,hb] at h; cases h
      | some p =>
        cases hr : tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) with
        | none => simp only [tc2FullTrace,hf,hb,hr,Option.map] at h; cases h
        | some rest =>
          have he : (t,p)::rest = tr := by
            apply Option.some.inj
            simpa only [tc2FullTrace,hf,hb,hr,Option.map] using h
          subst tr
          have hp := (tc2_actual_spec xs active p).mp (tc2_blocker_member xs active t.neg p hb).2
          change rb ∈ (p.1,true)::(tc2PositiveReq hs t.pos ++
            tc2RoleReq (hs++[⟨p.1,p.2,true⟩]) rest) at hm
          rcases List.mem_cons.mp hm with eq | ht
          · subst rb
            exact tc2_lookup_bound xs p.1 p.2 ((tc2_lookup_test p.2 xs p.1).mp hp.2)
          · rcases List.mem_append.mp ht with hpos | htail
            · obtain ⟨_,z,hz,he,_⟩ := tc2_positive_req_member hs t.pos rb hpos
              have hmem := tc2_positive_actual xs active U hs t hc (rcFirst_member _ _ _ _ F t hf).2
              have hztrue := (tc2_actual_spec xs active z).mp (hmem z hz)
              rw [← he]
              exact tc2_lookup_bound xs z.1 z.2 ((tc2_lookup_test z.2 xs z.1).mp hztrue.2)
            · exact tc2_roles_in_range xs active F s _ _ rest (rcConsistent_snoc xs _ hs hc hp.2) hr rb htail

#print axioms tc2_lookup_test
#print axioms tc2_lookup_bound
#print axioms tc2_known_append
#print axioms tc2_known_miss
#print axioms tc2_known_snoc
#print axioms tc2_clear_same
#print axioms tc2_clear_tail
#print axioms tc2_and_spec
#print axioms tc2_all_spec
#print axioms tc2_eligible_spec
#print axioms tc2_split_visible
#print axioms tc2_full_visible
#print axioms tc2_eligible_subset
#print axioms tc2_eligible_retained
#print axioms tc2_first_replay
#print axioms tc2_actual_spec
#print axioms tc2_blocker_member
#print axioms tc2_false_action
#print axioms tc2_true_action
#print axioms tc2_scan_replay
#print axioms tc2_trace_length
#print axioms tc2_positive_requirements
#print axioms tc2_role_head
#print axioms tc2_concrete_replay
#print axioms tc2_capture_replays
#print axioms tc2_positive_actual
#print axioms tc2_clear_absent
#print axioms tc2_actual_same_row
#print axioms tc2_known_none_of_actual
#print axioms tc2_fresh_blocker
#print axioms tc2_known_hit
#print axioms tc2_known_none_before
#print axioms tc2_positive_req_member
#print axioms tc2_role_true
#print axioms tc2_role_false
#print axioms tc2_roles_valid
#print axioms tc2_false_append
#print axioms tc2_positive_count
#print axioms tc2_external_count
#print axioms tc2_canonical_fits
#print axioms tc2_canonical_capture

#print axioms tc2_roles_in_range

end GlobalSingletonEncoding

/-! G2c2b: concrete roles to finite coordinate mask mass.
Coordinates are serialized in descending order (n-1,...,0). Repeated
external roles count only once. This extension uses the G2c2a candidate;
its prerequisites must also pass the fresh kernel audit. -/
namespace GlobalSingletonEncoding

def tc2bExternalRows : List (Nat × Bool) → List Nat
  | [] => []
  | (r,false)::rs => r :: tc2bExternalRows rs
  | (_,true)::rs => tc2bExternalRows rs

theorem tc2b_external_mem : ∀ rs r,
    r ∈ tc2bExternalRows rs ↔ (r,false) ∈ rs
  | [], _ => by simp [tc2bExternalRows]
  | (x,b)::rs, r => by
    cases b with
    | false =>
      simp [tc2bExternalRows, tc2b_external_mem rs r]
    | true =>
      simp [tc2bExternalRows, tc2b_external_mem rs r]

theorem tc2b_external_length : ∀ rs,
    (tc2bExternalRows rs).length = tc2FalseCount rs
  | [] => rfl
  | (r,b)::rs => by
    cases b <;> simp [tc2bExternalRows, tc2FalseCount, tc2b_external_length rs,
      Nat.add_comm]

theorem tc2b_rowMask_true (xs : List Nat) (r : Nat) :
    rowMask xs r = true ↔ r ∈ xs := by
  unfold rowMask
  constructor
  · intro h
    split at h
    · assumption
    · cases h
  · intro h
    exact ite_eq_left h

/-- Duplicates cannot inflate the number of occupied coordinates. -/
theorem tc2b_maskCount_le (n : Nat) : ∀ xs : List Nat,
    maskCount (rowMask xs) n ≤ xs.length
  | [] => by rw [maskCount_empty]; exact Nat.zero_le _
  | x::xs => by
    have ih := tc2b_maskCount_le n xs
    cases hm : rowMask xs x with
    | true =>
      have h : x ∈ xs := (tc2b_rowMask_true _ _).mp hm
      have he : rowMask (x::xs) = rowMask xs := by
        funext r
        cases he : rowMask xs r with
        | true =>
          have hr := (tc2b_rowMask_true _ _).mp he
          have hh : r ∈ x::xs := List.mem_cons_of_mem x hr
          exact (tc2b_rowMask_true _ _).mpr hh
        | false =>
          have hr : r ∉ xs := fun hp => Bool.noConfusion (he.symm.trans ((tc2b_rowMask_true _ _).mpr hp))
          have hh : r ∉ x::xs := by
            intro hc
            rcases List.mem_cons.mp hc with e | ht
            · subst r; exact hr h
            · exact hr ht
          cases e1 : rowMask (x::xs) r with
          | true => exact False.elim (hh ((tc2b_rowMask_true _ _).mp e1))
          | false => rfl
      rw [he, List.length_cons]
      exact Nat.le_trans ih (Nat.le_succ _)
    | false =>
      have h : x ∉ xs := fun hp => Bool.noConfusion (hm.symm.trans ((tc2b_rowMask_true _ _).mpr hp))
      rw [maskCount_cons x xs h, List.length_cons]
      by_cases hr : x < n <;> simp only [hr, ite_true, ite_false] <;> omega

def tc2bReqAt (hid ext : List Nat) (r : Nat) : Option Bool :=
  if rowMask hid r then some true
  else if rowMask ext r then some false else none

def tc2bRequirements (hid ext : List Nat) : Nat → TCRequirements
  | 0 => []
  | n+1 => tc2bReqAt hid ext n :: tc2bRequirements hid ext n

theorem tc2b_req_length (hid ext : List Nat) : ∀ n,
    (tc2bRequirements hid ext n).length = n
  | 0 => rfl
  | n+1 => by simp only [tc2bRequirements, List.length_cons, tc2b_req_length hid ext n]

theorem tc2b_req_ones (hid ext : List Nat) : ∀ n,
    tcOnes (tc2bRequirements hid ext n) = maskCount (rowMask hid) n
  | 0 => rfl
  | n+1 => by
    have ih := tc2b_req_ones hid ext n
    cases hh : rowMask hid n <;> cases he : rowMask ext n <;>
      simp only [tc2bRequirements, tc2bReqAt, hh, he, Bool.false_eq_true, reduceIte,
        tcOnes, maskCount, bitNat, ih, Nat.add_zero]

theorem tc2b_req_zeros_le (hid ext : List Nat) : ∀ n,
    tcZeros (tc2bRequirements hid ext n) ≤ maskCount (rowMask ext) n
  | 0 => Nat.le_refl 0
  | n+1 => by
    have ih := tc2b_req_zeros_le hid ext n
    cases hh : rowMask hid n <;> cases he : rowMask ext n <;>
      simp only [tc2bRequirements, tc2bReqAt, hh, he, Bool.false_eq_true, reduceIte,
        tcZeros, maskCount, bitNat, Nat.add_zero] <;> omega

/-- Head of the serialized mask refers to the highest remaining coordinate. -/
def tc2bMask : List Bool → TC2Mask
  | [] => fun _ => false
  | b::bs => fun r => if r = bs.length then b else tc2bMask bs r

theorem tc2b_match_tail (req : Option Bool) (rs : TCRequirements) (b : Bool) (bs : List Bool)
    (h : tcMatch (req::rs) (b::bs) = true) : tcMatch rs bs = true := by
  cases req with
  | none => exact h
  | some v =>
    by_cases he : b = v
    · simpa only [tcMatch, he, ite_true] using h
    · simp only [tcMatch, he, ite_false] at h; cases h

theorem tc2b_match_head (v b : Bool) (rs : TCRequirements) (bs : List Bool)
    (h : tcMatch (some v::rs) (b::bs) = true) : b = v := by
  by_cases he : b = v
  · exact he
  · simp only [tcMatch, he, ite_false] at h; cases h

theorem tc2b_match_roles (hid ext : List Nat)
    (hd : ∀ r, r ∈ hid → r ∉ ext) : ∀ n (bs : List Bool),
    bs.length = n → tcMatch (tc2bRequirements hid ext n) bs = true →
    ∀ r, r < n → (r ∈ hid → tc2bMask bs r = true) ∧
      (r ∈ ext → tc2bMask bs r = false)
  | 0, _, _, _, r, hr => False.elim (Nat.not_lt_zero r hr)
  | n+1, [], hl, _, _, _ => Nat.noConfusion hl
  | n+1, b::bs, hl, hm, r, hr => by
    have hl' : bs.length = n := by
      simp only [List.length_cons] at hl
      omega
    have ht : tcMatch (tc2bRequirements hid ext n) bs = true :=
      tc2b_match_tail (tc2bReqAt hid ext n) _ b bs hm
    by_cases he : r = n
    · subst r
      have hmask : tc2bMask (b::bs) n = b := by simp only [tc2bMask, hl', ite_true]
      constructor
      · intro hh
        have hv := (tc2b_rowMask_true hid n).mpr hh
        have hm' : tcMatch (some true::tc2bRequirements hid ext n) (b::bs) = true := by
          simpa only [tc2bRequirements, tc2bReqAt, hv, reduceIte] using hm
        exact hmask.trans (tc2b_match_head true b _ _ hm')
      · intro hx
        have hnot : n ∉ hid := fun h => hd n h hx
        have hv : rowMask hid n = false := by
          cases hv : rowMask hid n with
          | false => rfl
          | true => exact False.elim (hnot ((tc2b_rowMask_true hid n).mp hv))
        have hw := (tc2b_rowMask_true ext n).mpr hx
        have hm' : tcMatch (some false::tc2bRequirements hid ext n) (b::bs) = true := by
          simpa only [tc2bRequirements, tc2bReqAt, hv, hw, Bool.false_eq_true, reduceIte] using hm
        exact hmask.trans (tc2b_match_head false b _ _ hm')
    · have hr' : r < n := by omega
      have ht' := tc2b_match_roles hid ext hd n bs hl' ht r hr'
      simpa only [tc2bMask, hl', he, ite_false] using ht'

def tc2bTraceReq (n : Nat) (tr : List TC2Round) : TCRequirements :=
  tc2bRequirements (tc2BlockRows tr) (tc2bExternalRows (tc2RoleReq [] tr)) n

/-- Derive the requirements of the mass lemma from a concrete trace. -/
theorem tc2b_trace_requirements (xs : List Nat) (active : Nat → Bool) (F : List RCTerm)
    (w s : Nat) (tr : List TC2Round) (hn : tc2Normalized F)
    (hw : ∀ t, t ∈ F → t.pos.length ≤ w)
    (ht : tc2FullTrace xs active F s [] [] = some tr) :
    (tc2bTraceReq xs.length tr).length = xs.length ∧
      tcOnes (tc2bTraceReq xs.length tr) = s ∧
      tcZeros (tc2bTraceReq xs.length tr) ≤ w*s := by
  have hv := tc2_roles_valid xs active F hn s [] [] tr True.intro
    (fun _ hm => False.elim (by cases hm)) ht
  have hr := tc2_roles_in_range xs active F s [] [] tr True.intro ht
  have hb : ∀ r, r ∈ tc2BlockRows tr → r < xs.length := by
    intro r hm
    exact hr (r,true) ((tc2_role_true [] tr r).mpr hm)
  have hc := maskCount_length xs.length (tc2BlockRows tr) hv.1 hb
  have hlen : (tc2BlockRows tr).length = s := by
    unfold tc2BlockRows
    rw [List.length_map]
    exact tc2_trace_length xs active F s [] [] tr ht
  refine ⟨tc2b_req_length _ _ _, ?_, ?_⟩
  · unfold tc2bTraceReq
    rw [tc2b_req_ones, hc, hlen]
  · unfold tc2bTraceReq
    apply Nat.le_trans (tc2b_req_zeros_le _ _ _)
    apply Nat.le_trans (tc2b_maskCount_le _ _)
    rw [tc2b_external_length]
    exact tc2_external_count xs active F w hw s [] [] tr ht

theorem tc2b_trace_replay (xs : List Nat) (active : Nat → Bool) (F : List RCTerm)
    (s : Nat) (tr : List TC2Round) (hn : tc2Normalized F)
    (ht : tc2FullTrace xs active F s [] [] = some tr)
    (bs : List Bool) (hl : bs.length = xs.length)
    (hm : tcMatch (tc2bTraceReq xs.length tr) bs = true) :
    rcWorld xs.length (tc2Split xs (tc2bMask bs)) active F xs s [] [] = true := by
  have hv := tc2_roles_valid xs active F hn s [] [] tr True.intro
    (fun _ hp => False.elim (by cases hp)) ht
  have hr := tc2_roles_in_range xs active F s [] [] tr True.intro ht
  have hd : ∀ r, r ∈ tc2BlockRows tr → r ∉ tc2bExternalRows (tc2RoleReq [] tr) := by
    intro r h hx
    exact hv.2.2.2 r h ((tc2b_external_mem _ _).mp hx)
  apply tc2_capture_replays xs (tc2bMask bs) active F s tr ht
  intro rb hp
  rcases rb with ⟨r,b⟩
  have hbound : r < xs.length := hr (r,b) hp
  have hh := tc2b_match_roles (tc2BlockRows tr) (tc2bExternalRows (tc2RoleReq [] tr))
    hd xs.length bs hl hm r hbound
  cases b with
  | true => exact hh.1 ((tc2_role_true [] tr r).mp hp)
  | false => exact hh.2 ((tc2b_external_mem _ _).mpr hp)

/-- Exact mass bound for a concrete full run, with no supplied role counts. -/
theorem tc2b_concrete_capture_mass (xs : List Nat) (active : Nat → Bool) (F : List RCTerm)
    (w s : Nat) (tr : List TC2Round) (hn : tc2Normalized F)
    (hw : ∀ t, t ∈ F → t.pos.length ≤ w)
    (ht : tc2FullTrace xs active F s [] [] = some tr) :
    w^(w*s)*(w+1)^xs.length ≤ (w+1)^((w+1)*s)*tcBoolMass w 1 xs.length
      (fun bs => rcWorld xs.length (tc2Split xs (tc2bMask bs)) active F xs s [] []) := by
  obtain ⟨hl,hh,he⟩ := tc2b_trace_requirements xs active F w s tr hn hw ht
  have h := tc_capture_lower w s (tc2bTraceReq xs.length tr) hh he
  rw [hl] at h
  have hle := tc_event_le w 1 xs.length (tc2bTraceReq xs.length tr)
    (fun bs => rcWorld xs.length (tc2Split xs (tc2bMask bs)) active F xs s [] [])
    (fun bs hb hm => tc2b_trace_replay xs active F s tr hn ht bs
      ((finiteWords_mem [false,true] xs.length bs).mp hb).1 hm)
  exact Nat.le_trans h (Nat.mul_le_mul_left ((w+1)^((w+1)*s)) hle)

structure TC2BWorld where
  markers : List Nat
  active : Nat → Bool
  formula : List RCTerm

def tc2bFull (s : Nat) (x : TC2BWorld) : Option (List TC2Round) :=
  tc2FullTrace x.markers x.active x.formula s [] []

def tc2bBad (s : Nat) (x : TC2BWorld) : Bool :=
  match tc2bFull s x with
  | none => false
  | some _ => true

def tc2bWorldReq (n s : Nat) (x : TC2BWorld) : TCRequirements :=
  match tc2bFull s x with
  | none => []
  | some tr => tc2bTraceReq n tr

def tc2bCaptured (s : Nat) (x : TC2BWorld) (bs : List Bool) : Bool :=
  rcWorld x.markers.length (tc2Split x.markers (tc2bMask bs)) x.active x.formula x.markers s [] []

/-- Average concrete capture. World selection can depend on the original
experiment, but the selector and full run are evaluated before the split.
For the existential witness across base worlds and formulas, a later bridge
must choose x deterministically from that finite family before the split. -/
theorem tc2b_concrete_capture_average (worlds : List TC2BWorld) (W : TC2BWorld → Nat)
    (w s n : Nat)
    (hl : ∀ x, x ∈ worlds → x.markers.length = n)
    (hn : ∀ x, x ∈ worlds → tc2Normalized x.formula)
    (hw : ∀ x, x ∈ worlds → ∀ t, t ∈ x.formula → t.pos.length ≤ w) :
    (w^(w*s)*(w+1)^n)*massSum (fun x => if tc2bBad s x then W x else 0) worlds ≤
      (w+1)^((w+1)*s)*massSum (fun x => W x*tcBoolMass w 1 n (tc2bCaptured s x)) worlds := by
  apply tc_capture_average worlds W (tc2bBad s) (tc2bWorldReq n s) (tc2bCaptured s) w s n
  · intro x hx hb
    cases ht : tc2bFull s x with
    | none => simp only [tc2bBad, ht] at hb; cases hb
    | some tr =>
      have htrace : tc2FullTrace x.markers x.active x.formula s [] [] = some tr := ht
      have h := tc2b_trace_requirements x.markers x.active x.formula w s tr (hn x hx) (hw x hx) htrace
      rw [hl x hx] at h
      simpa only [tc2bWorldReq, ht] using h
  · intro x hx hb bs hbs hm
    cases ht : tc2bFull s x with
    | none => simp only [tc2bBad, ht] at hb; cases hb
    | some tr =>
      have htrace : tc2FullTrace x.markers x.active x.formula s [] [] = some tr := ht
      have hlen := (finiteWords_mem [false,true] n bs).mp hbs
      have hmatch : tcMatch (tc2bTraceReq x.markers.length tr) bs = true := by
        rw [hl x hx]
        simpa only [tc2bWorldReq, ht] using hm
      exact tc2b_trace_replay x.markers x.active x.formula s tr (hn x hx) htrace bs
        (hlen.1.trans (hl x hx).symm) hmatch

#print axioms tc2b_external_mem
#print axioms tc2b_external_length
#print axioms tc2b_rowMask_true
#print axioms tc2b_maskCount_le
#print axioms tc2b_req_length
#print axioms tc2b_req_ones
#print axioms tc2b_req_zeros_le
#print axioms tc2b_match_tail
#print axioms tc2b_match_head
#print axioms tc2b_match_roles
#print axioms tc2b_trace_requirements
#print axioms tc2b_trace_replay
#print axioms tc2b_concrete_capture_mass
#print axioms tc2b_concrete_capture_average

end GlobalSingletonEncoding

namespace GlobalSingletonEncoding
namespace ParallelCycleControls

-- Abstract, finite Event-A lower bridge. The concrete tower/cube adapter
-- must still prove that these lists are precisely its original witnesses.
def finiteBad (s : Nat) (F : List TC2BWorld) : Bool :=
  F.any (tc2bBad s)

def finiteRestricted (s : Nat) (F : List TC2BWorld) (bs : List Bool) : Bool :=
  F.any (fun x => tc2bCaptured s x bs)

theorem finite_bad_cube_lift {Ω : Type} (outcomes : List Ω) (W : Ω → Nat)
    (F : Ω → List TC2BWorld) (w s n : Nat)
    (hl : ∀ o, o ∈ outcomes → ∀ x, x ∈ F o → x.markers.length = n)
    (hn : ∀ o, o ∈ outcomes → ∀ x, x ∈ F o → tc2Normalized x.formula)
    (hw : ∀ o, o ∈ outcomes → ∀ x, x ∈ F o →
      ∀ t, t ∈ x.formula → t.pos.length ≤ w) :
    (w^(w*s)*(w+1)^n) * massSum (fun o => if finiteBad s (F o) then W o else 0) outcomes ≤
      (w+1)^((w+1)*s) * massSum
        (fun o => W o * tcBoolMass w 1 n (finiteRestricted s (F o))) outcomes := by
  rw [← massSum_scale, ← massSum_scale]
  apply tcMass_mono
  intro o ho
  cases hb : finiteBad s (F o) with
  | false => simp only [Bool.false_eq_true, reduceIte, Nat.mul_zero]; exact Nat.zero_le _
  | true =>
    obtain ⟨x,hx,hb'⟩ := List.any_eq_true.mp hb
    cases ht : tc2bFull s x with
    | none =>
      simp only [tc2bBad, ht] at hb'
      cases hb'
    | some tr =>
      have htrace : tc2FullTrace x.markers x.active x.formula s [] [] = some tr := ht
      have hm := tc2b_concrete_capture_mass x.markers x.active x.formula w s tr
        (hn o ho x hx) (hw o ho x hx) htrace
      change w^(w*s)*(w+1)^x.markers.length ≤
        (w+1)^((w+1)*s) * tcBoolMass w 1 x.markers.length (tc2bCaptured s x) at hm
      rw [hl o ho x hx] at hm
      have hd : tcBoolMass w 1 n (tc2bCaptured s x) ≤
          tcBoolMass w 1 n (finiteRestricted s (F o)) := by
        unfold tcBoolMass
        apply tcMass_mono
        intro bs _
        cases hc : tc2bCaptured s x bs with
        | false => simp only [Bool.false_eq_true, reduceIte]; exact Nat.zero_le _
        | true =>
          have hh : finiteRestricted s (F o) bs = true := List.any_eq_true.mpr ⟨x,hx,hc⟩
          simp only [hh, reduceIte]; exact Nat.le_refl _
      have h := Nat.mul_le_mul_left (W o)
        (Nat.le_trans hm (Nat.mul_le_mul_left _ hd))
      simp only [reduceIte]
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _))
        (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

#print axioms finite_bad_cube_lift
end ParallelCycleControls
end GlobalSingletonEncoding


/-! G2c2c: accepting base-query cylinders, exact reachability, and the
upper Event-A factor at a fixed split and fixed external assignment.
The construction of the lower decision trees is still a separate premise.
Coordinates here are serialized in list order (index 0 = head). A caller
using descending base-coordinate order must translate indices consistently.
Repeated compatible queries do not add a constraint; inconsistent branches
are discarded. Out-of-range reads reject rather than silently accept. -/
namespace GlobalSingletonEncoding

inductive BTTree where
  | leaf (value : Bool)
  | query (coord : Nat) (lo hi : BTTree)

def btRead : Nat → List Bool → Option Bool
  | _, [] => none
  | 0, b::_ => some b
  | i+1, _::bs => btRead i bs

def btEval : BTTree → List Bool → Bool
  | .leaf b, _ => b
  | .query i lo hi, bs =>
    match btRead i bs with
    | none => false
    | some false => btEval lo bs
    | some true => btEval hi bs

def btDepth : BTTree → Nat
  | .leaf _ => 0
  | .query _ lo hi => 1 + max (btDepth lo) (btDepth hi)

def btHeadAccept (r : Option Bool) (b : Bool) : Bool :=
  match r with
  | none => true
  | some v => decide (b = v)

def btForce (v : Bool) : Nat → TCRequirements → Option TCRequirements
  | _, [] => none
  | 0, r::rs => if btHeadAccept r v then some (some v::rs) else none
  | i+1, r::rs =>
    match btForce v i rs with
    | none => none
    | some us => some (r::us)

def btUsed : Option Bool → Nat
  | none => 0
  | some _ => 1

theorem bt_cons_match (r : Option Bool) (rs : TCRequirements) (b : Bool) (bs : List Bool) :
    tcMatch (r::rs) (b::bs) = true ↔ btHeadAccept r b = true ∧ tcMatch rs bs = true := by
  have he : tcMatch (r::rs) (b::bs) = (btHeadAccept r b && tcMatch rs bs) := by
    cases r with
    | none => rfl
    | some v => cases v <;> cases b <;> rfl
  rw [he]
  exact tc2_and_spec _ _

theorem bt_queries_cons (r : Option Bool) (rs : TCRequirements) :
    tcQueries (r::rs) = tcQueries rs + btUsed r := by
  cases r with
  | none => rfl
  | some b => cases b <;> simp only [tcQueries,tcZeros,tcOnes,btUsed] <;> omega

theorem bt_force_shape (v : Bool) : ∀ i rs us,
    btForce v i rs = some us → us.length = rs.length ∧ tcQueries us ≤ tcQueries rs + 1
  | i, [], _, h => by cases i <;> cases h
  | 0, r::rs, us, h => by
    cases hh : btHeadAccept r v with
    | false => simp only [btForce,hh,Bool.false_eq_true,reduceIte] at h; cases h
    | true =>
      have he : some (some v::rs) = some us := by simpa only [btForce,hh,reduceIte] using h
      have hv := Option.some.inj he
      subst us
      refine ⟨rfl,?_⟩
      rw [bt_queries_cons,bt_queries_cons]
      cases r <;> simp only [btUsed] <;> omega
  | i+1, r::rs, us, h => by
    cases hf : btForce v i rs with
    | none => simp only [btForce,hf] at h; cases h
    | some zs =>
      have he : some (r::zs) = some us := by simpa only [btForce,hf] using h
      have hv := Option.some.inj he
      subst us
      obtain ⟨hl,hq⟩ := bt_force_shape v i rs zs hf
      refine ⟨by simp only [List.length_cons,hl],?_⟩
      rw [bt_queries_cons,bt_queries_cons]
      omega

/-- A nonempty refinement represents exactly the old cylinder plus the read. -/
theorem bt_force_sound (v : Bool) : ∀ i rs us bs,
    btForce v i rs = some us → tcMatch us bs = true →
      tcMatch rs bs = true ∧ btRead i bs = some v
  | i, [], _, _, h, _ => by cases i <;> cases h
  | 0, r::rs, us, bs, h, hm => by
    cases hh : btHeadAccept r v with
    | false => simp only [btForce,hh,Bool.false_eq_true,reduceIte] at h; cases h
    | true =>
      have he : some (some v::rs) = some us := by simpa only [btForce,hh,reduceIte] using h
      have hv := Option.some.inj he
      subst us
      cases bs with
      | nil => cases v <;> cases hm
      | cons b bs =>
        obtain ⟨hb,ht⟩ := (bt_cons_match (some v) rs b bs).mp hm
        have heq : b = v := of_decide_eq_true hb
        subst b
        exact ⟨(bt_cons_match r rs v bs).mpr ⟨hh,ht⟩,rfl⟩
  | i+1, r::rs, us, bs, h, hm => by
    cases hf : btForce v i rs with
    | none => simp only [btForce,hf] at h; cases h
    | some zs =>
      have he : some (r::zs) = some us := by simpa only [btForce,hf] using h
      have hv := Option.some.inj he
      subst us
      cases bs with
      | nil =>
        cases r with
        | none => cases hm
        | some b => cases b <;> cases hm
      | cons b bs =>
        obtain ⟨hb,ht⟩ := (bt_cons_match r zs b bs).mp hm
        obtain ⟨hp,hr⟩ := bt_force_sound v i rs zs bs hf ht
        exact ⟨(bt_cons_match r rs b bs).mpr ⟨hb,hp⟩,hr⟩

theorem bt_force_complete (v : Bool) : ∀ i rs bs,
    tcMatch rs bs = true → btRead i bs = some v →
    ∃ us, btForce v i rs = some us ∧ tcMatch us bs = true
  | i, [], bs, hm, hr => by
    cases bs with
    | nil => cases i <;> cases hr
    | cons b bs => cases hm
  | _, r::_, [], hm, _ => by
    cases r with
    | none => cases hm
    | some b => cases b <;> cases hm
  | 0, r::rs, b::bs, hm, hr => by
    have he : b = v := Option.some.inj hr
    subst b
    obtain ⟨hb,ht⟩ := (bt_cons_match r rs v bs).mp hm
    refine ⟨some v::rs,?_,?_⟩
    · simp only [btForce,hb,reduceIte]
    · apply (bt_cons_match (some v) rs v bs).mpr
      exact ⟨decide_eq_true rfl,ht⟩
  | i+1, r::rs, b::bs, hm, hr => by
    obtain ⟨hb,ht⟩ := (bt_cons_match r rs b bs).mp hm
    obtain ⟨us,hf,hmu⟩ := bt_force_complete v i rs bs ht hr
    refine ⟨r::us,?_,(bt_cons_match r us b bs).mpr ⟨hb,hmu⟩⟩
    simp only [btForce,hf]

def btUnder (k : TCRequirements → List TCRequirements) : Option TCRequirements → List TCRequirements
  | none => []
  | some rs => k rs

theorem bt_under_mem (k : TCRequirements → List TCRequirements) (o : Option TCRequirements)
    (r : TCRequirements) : r ∈ btUnder k o ↔ ∃ u, o = some u ∧ r ∈ k u := by
  cases o with
  | none =>
    exact ⟨fun h => False.elim (List.not_mem_nil h),fun ⟨_,h,_⟩ => by cases h⟩
  | some v =>
    constructor
    · intro h; exact ⟨v,rfl,h⟩
    · rintro ⟨u,h,hm⟩
      have he := Option.some.inj h
      subst u
      exact hm

def btLeaves : BTTree → TCRequirements → List TCRequirements
  | .leaf false, _ => []
  | .leaf true, rs => [rs]
  | .query i lo hi, rs =>
    btUnder (fun u => btLeaves lo u) (btForce false i rs) ++
      btUnder (fun u => btLeaves hi u) (btForce true i rs)

theorem bt_leaf_shape : ∀ T rs u,
    u ∈ btLeaves T rs → u.length = rs.length ∧ tcQueries u ≤ tcQueries rs + btDepth T
  | .leaf false, _, _, h => False.elim (List.not_mem_nil h)
  | .leaf true, rs, u, h => by
    rcases List.mem_cons.mp h with he | ht
    · subst u; exact ⟨rfl, by simp only [btDepth,Nat.add_zero,Nat.le_refl]⟩
    · exact False.elim (List.not_mem_nil ht)
  | .query i lo hi, rs, u, h => by
    change u ∈ btUnder (fun z => btLeaves lo z) (btForce false i rs) ++
      btUnder (fun z => btLeaves hi z) (btForce true i rs) at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨z,hf,hm⟩ := (bt_under_mem _ _ _).mp h
      obtain ⟨hl,hq⟩ := bt_force_shape false i rs z hf
      obtain ⟨hl',hq'⟩ := bt_leaf_shape lo z u hm
      refine ⟨hl'.trans hl,?_⟩
      have hd : btDepth lo ≤ max (btDepth lo) (btDepth hi) := Nat.le_max_left _ _
      simp only [btDepth]
      omega
    · obtain ⟨z,hf,hm⟩ := (bt_under_mem _ _ _).mp h
      obtain ⟨hl,hq⟩ := bt_force_shape true i rs z hf
      obtain ⟨hl',hq'⟩ := bt_leaf_shape hi z u hm
      refine ⟨hl'.trans hl,?_⟩
      have hd : btDepth hi ≤ max (btDepth lo) (btDepth hi) := Nat.le_max_right _ _
      simp only [btDepth]
      omega

theorem bt_leaf_sound : ∀ T rs u bs,
    u ∈ btLeaves T rs → tcMatch u bs = true → tcMatch rs bs = true ∧ btEval T bs = true
  | .leaf false, _, _, _, h, _ => False.elim (List.not_mem_nil h)
  | .leaf true, rs, u, _, h, hm => by
    rcases List.mem_cons.mp h with he | ht
    · subst u; exact ⟨hm,rfl⟩
    · exact False.elim (List.not_mem_nil ht)
  | .query i lo hi, rs, u, bs, h, hm => by
    change u ∈ btUnder (fun z => btLeaves lo z) (btForce false i rs) ++
      btUnder (fun z => btLeaves hi z) (btForce true i rs) at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨z,hf,hmem⟩ := (bt_under_mem _ _ _).mp h
      obtain ⟨hbase,he⟩ := bt_leaf_sound lo z u bs hmem hm
      obtain ⟨hr,hread⟩ := bt_force_sound false i rs z bs hf hbase
      exact ⟨hr,by simp only [btEval,hread,he]⟩
    · obtain ⟨z,hf,hmem⟩ := (bt_under_mem _ _ _).mp h
      obtain ⟨hbase,he⟩ := bt_leaf_sound hi z u bs hmem hm
      obtain ⟨hr,hread⟩ := bt_force_sound true i rs z bs hf hbase
      exact ⟨hr,by simp only [btEval,hread,he]⟩

theorem bt_leaf_complete : ∀ T rs bs,
    tcMatch rs bs = true → btEval T bs = true →
    ∃ u, u ∈ btLeaves T rs ∧ tcMatch u bs = true
  | .leaf false, _, _, _, he => by cases he
  | .leaf true, rs, _, hm, _ => ⟨rs,List.Mem.head [],hm⟩
  | .query i lo hi, rs, bs, hm, he => by
    cases hr : btRead i bs with
    | none => simp only [btEval,hr] at he; cases he
    | some b =>
      cases b with
      | false =>
        obtain ⟨z,hf,hz⟩ := bt_force_complete false i rs bs hm hr
        have hl : btEval lo bs = true := by simpa only [btEval,hr] using he
        obtain ⟨u,hu,ht⟩ := bt_leaf_complete lo z bs hz hl
        refine ⟨u,?_,ht⟩
        apply List.mem_append.mpr
        exact Or.inl ((bt_under_mem _ _ _).mpr ⟨z,hf,hu⟩)
      | true =>
        obtain ⟨z,hf,hz⟩ := bt_force_complete true i rs bs hm hr
        have hh : btEval hi bs = true := by simpa only [btEval,hr] using he
        obtain ⟨u,hu,ht⟩ := bt_leaf_complete hi z bs hz hh
        refine ⟨u,?_,ht⟩
        apply List.mem_append.mpr
        exact Or.inr ((bt_under_mem _ _ _).mpr ⟨z,hf,hu⟩)

theorem bt_any_spec (rs : List TCRequirements) (bs : List Bool) :
    tcAny rs bs = true ↔ ∃ r, r ∈ rs ∧ tcMatch r bs = true := by
  unfold tcAny
  exact List.any_eq_true

theorem bt_disjoint_append (n : Nat) : ∀ xs ys,
    tcDisjoint n xs → tcDisjoint n ys →
    (∀ x, x ∈ xs → ∀ y, y ∈ ys → ∀ bs,
      bs ∈ finiteWords [false,true] n → tcMatch x bs = true → tcMatch y bs = true → False) →
    tcDisjoint n (xs++ys)
  | [], ys, _, hy, _ => hy
  | x::xs, ys, hx, hy, hc => by
    refine ⟨?_,bt_disjoint_append n xs ys hx.2 hy
      (fun u hu => hc u (List.mem_cons_of_mem x hu))⟩
    intro bs hb hm
    cases ha : tcAny (xs++ys) bs with
    | false => rfl
    | true =>
      obtain ⟨u,hu,ht⟩ := (bt_any_spec _ _).mp ha
      rcases List.mem_append.mp hu with hl | hr
      · have hf := hx.1 bs hb hm
        have hg := (bt_any_spec _ _).mpr ⟨u,hl,ht⟩
        rw [hf] at hg
        cases hg
      · exact False.elim (hc x (List.Mem.head xs) u hr bs hb hm ht)

theorem bt_leaf_disjoint (n : Nat) : ∀ T rs, tcDisjoint n (btLeaves T rs)
  | .leaf false, _ => True.intro
  | .leaf true, _ => ⟨fun _ _ _ => rfl,True.intro⟩
  | .query i lo hi, rs => by
    change tcDisjoint n (btUnder (fun z => btLeaves lo z) (btForce false i rs) ++
      btUnder (fun z => btLeaves hi z) (btForce true i rs))
    apply bt_disjoint_append
    · cases hf : btForce false i rs with
      | none => simp only [btUnder,tcDisjoint]
      | some z => simpa only [hf,btUnder] using bt_leaf_disjoint n lo z
    · cases hf : btForce true i rs with
      | none => simp only [btUnder,tcDisjoint]
      | some z => simpa only [hf,btUnder] using bt_leaf_disjoint n hi z
    · intro x hx y hy bs _ hmx hmy
      obtain ⟨u,hf,hu⟩ := (bt_under_mem _ _ _).mp hx
      obtain ⟨v,hg,hv⟩ := (bt_under_mem _ _ _).mp hy
      have h0 := (bt_force_sound false i rs u bs hf (bt_leaf_sound lo u x bs hu hmx).1).2
      have h1 := (bt_force_sound true i rs v bs hg (bt_leaf_sound hi v y bs hv hmy).1).2
      rw [h0] at h1
      cases h1

def btBlank : Nat → TCRequirements
  | 0 => []
  | n+1 => none::btBlank n

theorem bt_blank_shape : ∀ n, (btBlank n).length = n ∧ tcQueries (btBlank n) = 0
  | 0 => ⟨rfl,rfl⟩
  | n+1 => by
    obtain ⟨hl,hq⟩ := bt_blank_shape n
    refine ⟨by simp only [btBlank,List.length_cons,hl],?_⟩
    simp only [btBlank,bt_queries_cons,hq,btUsed,Nat.add_zero]

theorem bt_blank_match : ∀ n (bs : List Bool), bs.length = n → tcMatch (btBlank n) bs = true
  | 0, [], _ => rfl
  | 0, _::_, h => Nat.noConfusion h
  | _+1, [], h => Nat.noConfusion h
  | n+1, _::bs, h => bt_blank_match n bs (Nat.succ.inj h)

theorem bt_cube_length : ∀ mask bs, tcCubeFits mask bs → bs.length = mask.length
  | [], [], _ => rfl
  | [], _::_, h => False.elim h
  | _::_, [], h => False.elim h
  | _::ms, _::bs, h => congrArg Nat.succ (bt_cube_length ms bs h.2)

def btAccepting (n : Nat) (T : BTTree) : List TCRequirements := btLeaves T (btBlank n)

def btReach (n : Nat) (T : BTTree) (mask : List Bool) : Bool :=
  tcAny ((btAccepting n T).map tcReachReq) mask

theorem bt_accepting_spec (n : Nat) (T : BTTree) (bs : List Bool) (hl : bs.length = n) :
    tcAny (btAccepting n T) bs = true ↔ btEval T bs = true := by
  rw [bt_any_spec]
  exact ⟨fun ⟨r,hr,hm⟩ => (bt_leaf_sound T (btBlank n) r bs hr hm).2,
    fun he => bt_leaf_complete T (btBlank n) bs (bt_blank_match n bs hl) he⟩

/-- This is the concrete existential event, not a count of reachable leaves. -/
theorem bt_reach_spec (n : Nat) (T : BTTree) (mask : List Bool) (hl : mask.length = n) :
    btReach n T mask = true ↔ ∃ bs, tcCubeFits mask bs ∧ btEval T bs = true := by
  unfold btReach
  rw [bt_any_spec]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hr
    subst r
    obtain ⟨bs,hfit,hmatch⟩ := (tc_reach_semantics u mask).mp hm
    exact ⟨bs,hfit,(bt_leaf_sound T (btBlank n) u bs hu hmatch).2⟩
  · rintro ⟨bs,hfit,he⟩
    have hlen := (bt_cube_length mask bs hfit).trans hl
    obtain ⟨u,hu,hm⟩ := bt_leaf_complete T (btBlank n) bs (bt_blank_match n bs hlen) he
    exact ⟨tcReachReq u,List.mem_map.mpr ⟨u,hu,rfl⟩,(tc_reach_semantics u mask).mpr ⟨bs,hfit,hm⟩⟩

theorem bt_aux_mass (z o n : Nat) (T : BTTree) :
    tcUnionMass z o n (btAccepting n T) = tcBoolMass z o n (btEval T) := by
  unfold tcUnionMass tcBoolMass
  apply massSum_congr
  intro bs hb
  have h := bt_accepting_spec n T bs ((finiteWords_mem [false,true] n bs).mp hb).1
  cases ha : tcAny (btAccepting n T) bs with
  | false =>
    cases he : btEval T bs with
    | false => rfl
    | true =>
      have hf := h.mpr he
      rw [ha] at hf
      cases hf
  | true =>
    have he := h.mp ha
    simp only [he,reduceIte]

theorem bt_tree_reachable_bound (a q n D : Nat) (ha : a ≤ q) (T : BTTree)
    (hd : btDepth T ≤ D) :
    ((q+a)^n*q^D)*tcBoolMass (q-a) a n (btReach n T) ≤
      (q^n*(q+a)^D)*tcBoolMass q a n (btEval T) := by
  have hshape : ∀ r, r ∈ btAccepting n T → r.length = n ∧ tcQueries r ≤ D := by
    intro r hr
    obtain ⟨hl,hq⟩ := bt_leaf_shape T (btBlank n) r hr
    obtain ⟨hbl,hbq⟩ := bt_blank_shape n
    refine ⟨hl.trans hbl,?_⟩
    rw [hbq,Nat.zero_add] at hq
    exact Nat.le_trans hq hd
  have h := tc_reachable_family a q n D ha (btAccepting n T)
    (fun r hr => (hshape r hr).1) (fun r hr => (hshape r hr).2)
    (bt_leaf_disjoint n T (btBlank n))
  rw [bt_aux_mass q a n T] at h
  exact h

/-- Exact finite Fubini; neither event independence nor positive weights is required. -/
theorem bt_mass_swap {α β : Type} (W : α → β → Nat) (ys : List β) : ∀ xs : List α,
    massSum (fun x => massSum (W x) ys) xs =
      massSum (fun y => massSum (fun x => W x y) xs) ys
  | [] => by
    change 0 = massSum (fun _ : β => 0) ys
    rw [massSum_const,Nat.zero_mul]
  | x::xs => by
    change massSum (W x) ys + massSum (fun t => massSum (W t) ys) xs =
      massSum (fun y => W x y + massSum (fun t => W t y) xs) ys
    rw [bt_mass_swap W ys xs,tcMass_add]

/-- At a fixed split/external assignment, the lower world's kernels and
terms depend on b, but not on xs. Only the *evaluation tree* may depend on
xs, since for leaf extraction we fix all hidden addresses. hsem is the
remaining lower-tree compilation contract, not a probability premise. -/
theorem bt_marker_aux_bound (a q n L w s : Nat) (ds : MarkerDomains)
    (ext : RCExternal) (active : List Bool → Nat → Bool) (F : List Bool → List RCTerm)
    (tree : List Nat → BTTree)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length)
    (hw : ∀ b, b ∈ finiteWords [false,true] n → ∀ t, t ∈ F b → t.neg.length ≤ w)
    (hsem : ∀ xs, xs ∈ markerWorlds ds → ∀ b, b ∈ finiteWords [false,true] n →
      btEval (tree xs) b = rcWorld ds.length ext (active b) (F b) xs s [] []) :
    (L-s*w)^s * massSum (fun xs => tcBoolMass q a n (btEval (tree xs))) (markerWorlds ds) ≤
      (w^s*markerCount ds)*(q+a)^n := by
  let W := wordWeight (tcWeight q a)
  have hs : massSum (fun xs => tcBoolMass q a n (btEval (tree xs))) (markerWorlds ds) =
      massSum (fun b => W b * rcWins ds ext (active b) (F b) s) (finiteWords [false,true] n) := by
    unfold tcBoolMass
    rw [bt_mass_swap (fun xs b => if btEval (tree xs) b then wordWeight (tcWeight q a) b else 0)
      (finiteWords [false,true] n) (markerWorlds ds)]
    apply massSum_congr
    intro b hb
    unfold rcWins
    rw [← massSum_scale]
    apply massSum_congr
    intro xs hx
    rw [hsem xs hx b hb]
    cases rcWorld ds.length ext (active b) (F b) xs s [] [] <;>
      simp only [Bool.false_eq_true,reduceIte,Nat.mul_one,Nat.mul_zero,W]
  rw [hs,← massSum_scale]
  calc
    _ ≤ massSum (fun b => (w^s*markerCount ds)*W b) (finiteWords [false,true] n) := by
      apply tcMass_mono
      intro b hb
      have h := rc_adaptive_bound ds L w s ext (active b) (F b) (hw b hb) hn hL
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (W b) h
    _ = _ := by rw [massSum_scale]; exact congrArg (fun x => (w^s*markerCount ds)*x) (tc_total_mass q a n)

/-- Upper reachable mass, averaged over the independent hidden-marker law.
No accepting-family, disjointness, or probability estimate is supplied.
The only execution premise is a bounded, semantically correct base tree
for each hidden world. The lower-family compiler must supply that premise. -/
theorem bt_marker_reachable_bound (a q n D L w s : Nat) (ha : a ≤ q) (ds : MarkerDomains)
    (ext : RCExternal) (active : List Bool → Nat → Bool) (F : List Bool → List RCTerm)
    (tree : List Nat → BTTree)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length)
    (hw : ∀ b, b ∈ finiteWords [false,true] n → ∀ t, t ∈ F b → t.neg.length ≤ w)
    (hd : ∀ xs, xs ∈ markerWorlds ds → btDepth (tree xs) ≤ D)
    (hsem : ∀ xs, xs ∈ markerWorlds ds → ∀ b, b ∈ finiteWords [false,true] n →
      btEval (tree xs) b = rcWorld ds.length ext (active b) (F b) xs s [] []) :
    (L-s*w)^s * (((q+a)^n*q^D) *
      massSum (fun xs => tcBoolMass (q-a) a n (btReach n (tree xs))) (markerWorlds ds)) ≤
      (q^n*(q+a)^D)*((w^s*markerCount ds)*(q+a)^n) := by
  have hr : ((q+a)^n*q^D) *
      massSum (fun xs => tcBoolMass (q-a) a n (btReach n (tree xs))) (markerWorlds ds) ≤
      (q^n*(q+a)^D)*massSum (fun xs => tcBoolMass q a n (btEval (tree xs))) (markerWorlds ds) := by
    rw [← massSum_scale,← massSum_scale]
    apply tcMass_mono
    intro xs hx
    exact bt_tree_reachable_bound a q n D ha (tree xs) (hd xs hx)
  have hb := bt_marker_aux_bound a q n L w s ds ext active F tree hn hL hw hsem
  calc
    _ ≤ (L-s*w)^s * ((q^n*(q+a)^D)*
          massSum (fun xs => tcBoolMass q a n (btEval (tree xs))) (markerWorlds ds)) :=
        Nat.mul_le_mul_left _ hr
    _ = (q^n*(q+a)^D) * ((L-s*w)^s *
          massSum (fun xs => tcBoolMass q a n (btEval (tree xs))) (markerWorlds ds)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hb


/-! The constants of Lemma 4.3 can also be obtained without exp/log/Real.
A finite product estimate is enough for p=1/(4A). -/
theorem bt_binomial_margin (q : Nat) : ∀ k, k ≤ q → (q+1)^k*(q-k) ≤ q^(k+1)
  | 0, _ => by simp only [Nat.pow_zero,Nat.one_mul,Nat.sub_zero,Nat.zero_add,Nat.pow_one,Nat.le_refl]
  | k+1, hk => by
    have hprev := bt_binomial_margin q k (by omega)
    have he : q-k = (q-(k+1))+1 := by omega
    have hstep : (q+1)*(q-(k+1)) ≤ q*(q-k) := by
      rw [he,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    calc
      _ = (q+1)^k*((q+1)*(q-(k+1))) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ (q+1)^k*(q*(q-k)) := Nat.mul_le_mul_left _ hstep
      _ = q*((q+1)^k*(q-k)) := by ac_rfl
      _ ≤ q*q^(k+1) := Nat.mul_le_mul_left _ hprev
      _ = _ := by rw [Nat.pow_succ q (k+1),Nat.mul_comm]

theorem bt_one_plus_bound (A : Nat) (hA : 0 < A) : (4*A+1)^A ≤ 2*(4*A)^A := by
  let Q := 4*A
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hhalf : Q ≤ 2*(Q-A) := by dsimp [Q]; omega
  have h := bt_binomial_margin Q A (by dsimp [Q]; omega)
  have hh : Q*((Q+1)^A) ≤ Q*(2*Q^A) := by
    calc
      _ = (Q+1)^A*Q := Nat.mul_comm _ _
      _ ≤ (Q+1)^A*(2*(Q-A)) := Nat.mul_le_mul_left _ hhalf
      _ = 2*((Q+1)^A*(Q-A)) := by ac_rfl
      _ ≤ 2*Q^(A+1) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  exact cancel_positive_factor Q _ _ hQ hh

theorem bt_pow_blocks (x A : Nat) : ∀ s, x^(s*A) = (x^A)^s
  | 0 => by simp only [Nat.zero_mul,Nat.pow_zero]
  | s+1 => by rw [Nat.succ_mul,Nat.pow_add,bt_pow_blocks x A s,Nat.pow_succ]

theorem bt_thinning_factor (A s : Nat) (hA : 0 < A) :
    (4*A+1)^(s*A) ≤ 2^s*(4*A)^(s*A) := by
  rw [bt_pow_blocks (4*A+1) A s,bt_pow_blocks (4*A) A s,← power_product]
  exact tc_pow_mono _ _ (bt_one_plus_bound A hA) s

/-- The precise cleared-denominator form of (4w/L)^s. The count is over
marker assignments and thinning masks with weights Q-1 and 1, Q=4A.
In particular no fixed-alphabet-size premise is needed. -/
theorem bt_marker_lemma43 (A n L w s : Nat) (hA : 0 < A) (hm : 2*(s*w) ≤ L)
    (ds : MarkerDomains) (ext : RCExternal)
    (active : List Bool → Nat → Bool) (F : List Bool → List RCTerm) (tree : List Nat → BTTree)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length)
    (hw : ∀ b, b ∈ finiteWords [false,true] n → ∀ t, t ∈ F b → t.neg.length ≤ w)
    (hd : ∀ xs, xs ∈ markerWorlds ds → btDepth (tree xs) ≤ s*A)
    (hsem : ∀ xs, xs ∈ markerWorlds ds → ∀ b, b ∈ finiteWords [false,true] n →
      btEval (tree xs) b = rcWorld ds.length ext (active b) (F b) xs s [] []) :
    L^s * massSum (fun xs => tcBoolMass (4*A-1) 1 n (btReach n (tree xs))) (markerWorlds ds) ≤
      (4*w)^s*(4*A)^n*markerCount ds := by
  let Q := 4*A
  let K := (L-s*w)^s
  let R := massSum (fun xs => tcBoolMass (Q-1) 1 n (btReach n (tree xs))) (markerWorlds ds)
  let C := w^s*markerCount ds
  have hQ : 0 < Q := by dsimp [Q]; omega
  have h1 : 1 ≤ Q := hQ
  have hraw := bt_marker_reachable_bound 1 Q n (s*A) L w s h1 ds ext active F tree hn hL hw hd hsem
  have hh : (Q+1)^n*(Q^(s*A)*(K*R)) ≤ (Q+1)^n*(Q^n*(Q+1)^(s*A)*C) := by
    simpa only [K,R,C,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hraw
  have hcancel := cancel_positive_factor ((Q+1)^n) _ _
    (positive_nat_power (Q+1) (by omega) n) hh
  have hp : (Q+1)^(s*A) ≤ 2^s*Q^(s*A) := bt_thinning_factor A s hA
  have ht : Q^(s*A)*(K*R) ≤ Q^(s*A)*(2^s*(Q^n*C)) := by
    calc
      _ ≤ Q^n*(Q+1)^(s*A)*C := hcancel
      _ ≤ Q^n*(2^s*Q^(s*A))*C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
      _ = _ := by ac_rfl
  have hfinal := cancel_positive_factor (Q^(s*A)) _ _ (positive_nat_power Q hQ (s*A)) ht
  have hmargin : L ≤ 2*(L-s*w) := by omega
  change L^s*R ≤ (4*w)^s*Q^n*markerCount ds
  calc
    _ ≤ (2*(L-s*w))^s*R := Nat.mul_le_mul_right _ (tc_pow_mono _ _ hmargin s)
    _ = 2^s*(K*R) := by rw [power_product,Nat.mul_assoc]
    _ ≤ 2^s*(2^s*(Q^n*C)) := Nat.mul_le_mul_left _ hfinal
    _ = _ := by
      have he : 4^s = 2^s*2^s := power_product 2 2 s
      dsimp [C]
      rw [power_product 4 w s,he]
      ac_rfl

#print axioms bt_cons_match
#print axioms bt_queries_cons
#print axioms bt_force_shape
#print axioms bt_force_sound
#print axioms bt_force_complete
#print axioms bt_under_mem
#print axioms bt_leaf_shape
#print axioms bt_leaf_sound
#print axioms bt_leaf_complete
#print axioms bt_any_spec
#print axioms bt_disjoint_append
#print axioms bt_leaf_disjoint
#print axioms bt_blank_shape
#print axioms bt_blank_match
#print axioms bt_cube_length
#print axioms bt_accepting_spec
#print axioms bt_reach_spec
#print axioms bt_aux_mass
#print axioms bt_tree_reachable_bound
#print axioms bt_mass_swap
#print axioms bt_marker_aux_bound
#print axioms bt_marker_reachable_bound
#print axioms bt_binomial_margin
#print axioms bt_one_plus_bound
#print axioms bt_pow_blocks
#print axioms bt_thinning_factor
#print axioms bt_marker_lemma43
end GlobalSingletonEncoding

namespace GlobalSingletonEncoding
namespace Cycle02Controls

/-- Semantics-only adapter: on a single cube, tree reachability is exactly
existence of a successful run as soon as pointwise process semantics is supplied.
This does not construct such a tree or bound its depth. -/
theorem bt_process_reach_iff (n : Nat) (T : BTTree)
    (run : List Bool → Bool)
    (hsem : ∀ b, b.length = n → btEval T b = run b)
    (mask : List Bool) (hl : mask.length = n) :
    btReach n T mask = true ↔ ∃ b, tcCubeFits mask b ∧ run b = true := by
  rw [bt_reach_spec n T mask hl]
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨b,hb,(hsem b ((bt_cube_length mask b hb).trans hl)).symm.trans h⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨b,hb,(hsem b ((bt_cube_length mask b hb).trans hl)).trans h⟩

/-- The stronger intermediate constant from the analytic note, with all
denominators cleared. G2c2c itself needs only the weaker factor 2. -/
theorem bt_four_thirds (A : Nat) (hA : 0 < A) :
    3 * (4*A+1)^A ≤ 4 * (4*A)^A := by
  have h := bt_binomial_margin (4*A) A (by omega)
  have hs : 4*A-A = 3*A := by omega
  rw [hs, Nat.pow_succ] at h
  apply cancel_positive_factor A _ _ hA
  calc
    _ = (4*A+1)^A*(3*A) := by ac_rfl
    _ ≤ (4*A)^A*(4*A) := h
    _ = _ := by ac_rfl

#print axioms bt_process_reach_iff
#print axioms bt_four_thirds
end Cycle02Controls
end GlobalSingletonEncoding


/-! G3a: bounded base-tree compiler from a predeclared lower provider.
The provider is indexed by positive memory, hit-only history and prefix
length; it is a fixed argument, not a function of the hidden world.
The explicit length budget is shared between both pieces of memory.
An exact lower-DNF family enumeration in the original tower is G3b.
-/
namespace GlobalSingletonEncoding

structure G3Term where
  lower : List Bool → Bool
  pos : List RCAddress
  neg : List RCAddress

def g3Term (b : List Bool) (t : G3Term) : RCTerm := ⟨t.lower b,t.pos,t.neg⟩

def g3Formula (F : List G3Term) (b : List Bool) : List RCTerm := F.map (g3Term b)

def g3Test (ext : RCExternal) (active : List Bool → Nat → Bool)
    (U : List RCAddress) (hs : List MarkerObservation) (b : List Bool) (t : G3Term) : Bool :=
  rcEligible ext (active b) U hs (g3Term b t)

def g3Hits (hs : List MarkerObservation) : Prop := ∀ o, o ∈ hs → o.hit = true

def g3KeyOK (C U : List RCAddress) (hs : List MarkerObservation) : Prop :=
  (∀ p, p ∈ U → p ∈ C) ∧ (∀ o, o ∈ hs → o.hit = true ∧ (o.row,o.addr) ∈ C)

theorem g3_key_extend (C U ps : List RCAddress) (hs : List MarkerObservation) (p : RCAddress)
    (h : g3KeyOK C U hs) (hp : ∀ q, q ∈ ps → q ∈ C) (hb : p ∈ C) :
    g3KeyOK C (ps++U) (hs++[⟨p.1,p.2,true⟩]) := by
  constructor
  · intro q hq
    rcases List.mem_append.mp hq with hl | hr
    · exact hp q hl
    · exact h.1 q hr
  · intro o ho
    rcases List.mem_append.mp ho with hl | hr
    · exact h.2 o hl
    · rcases List.mem_cons.mp hr with he | ht
      · subst o; exact ⟨rfl,hb⟩
      · cases ht

/-! Composition is total even for a provider that has an out-of-range
read in an unreachable branch. Such a read rejects in btEval and is
compiled to the false continuation, rather than being silently traversed. -/
def g3Bind (n : Nat) : BTTree → BTTree → BTTree → BTTree
  | .leaf false, lo, _ => lo
  | .leaf true, _, hi => hi
  | .query i l r, lo, hi =>
    if i < n then .query i (g3Bind n l lo hi) (g3Bind n r lo hi) else lo

theorem g3_read_in_range : ∀ (bs : List Bool) i, i < bs.length → ∃ v, btRead i bs = some v
  | [], _, h => by simp at h
  | b::_, 0, _ => ⟨b,rfl⟩
  | _::bs, i+1, h => g3_read_in_range bs i (by simp only [List.length_cons] at h; omega)

theorem g3_read_out_of_range : ∀ (bs : List Bool) i, bs.length ≤ i → btRead i bs = none
  | [], i, _ => by cases i <;> rfl
  | _::bs, 0, h => by simp at h
  | _::bs, i+1, h => g3_read_out_of_range bs i (by simp only [List.length_cons] at h; omega)

theorem g3_bind_eval (n : Nat) (b : List Bool) (hb : b.length = n) : ∀ T lo hi,
    btEval (g3Bind n T lo hi) b = if btEval T b then btEval hi b else btEval lo b
  | .leaf false, _, _ => rfl
  | .leaf true, _, _ => rfl
  | .query i l r, lo, hi => by
    by_cases he : i < n
    · obtain ⟨v,hv⟩ := g3_read_in_range b i (by rw [hb]; exact he)
      cases v with
      | false => simpa only [g3Bind,ite_eq_left he,btEval,hv] using g3_bind_eval n b hb l lo hi
      | true => simpa only [g3Bind,ite_eq_left he,btEval,hv] using g3_bind_eval n b hb r lo hi
    · have hv := g3_read_out_of_range b i (by omega)
      simp only [g3Bind,ite_eq_right he,btEval,hv,Bool.false_eq_true,reduceIte]

theorem g3_bind_depth (n cap : Nat) (lo hi : BTTree) (hl : btDepth lo ≤ cap)
    (hh : btDepth hi ≤ cap) : ∀ T,
    btDepth (g3Bind n T lo hi) ≤ btDepth T + cap
  | .leaf false => by simpa only [g3Bind,btDepth,Nat.zero_add] using hl
  | .leaf true => by simpa only [g3Bind,btDepth,Nat.zero_add] using hh
  | .query i l r => by
    by_cases he : i < n
    · have h1 := g3_bind_depth n cap lo hi hl hh l
      have h2 := g3_bind_depth n cap lo hi hl hh r
      have h3 : btDepth l ≤ max (btDepth l) (btDepth r) := Nat.le_max_left _ _
      have h4 : btDepth r ≤ max (btDepth l) (btDepth r) := Nat.le_max_right _ _
      have hm : max (btDepth (g3Bind n l lo hi)) (btDepth (g3Bind n r lo hi)) ≤
          max (btDepth l) (btDepth r) + cap := by
        by_cases hc : btDepth (g3Bind n l lo hi) ≤ btDepth (g3Bind n r lo hi)
        · rw [Nat.max_eq_right hc]; omega
        · have hd : btDepth (g3Bind n r lo hi) ≤ btDepth (g3Bind n l lo hi) := by omega
          rw [Nat.max_eq_left hd]; omega
      simp only [g3Bind,ite_eq_left he,btDepth]
      omega
    · rw [g3Bind,ite_eq_right he]
      omega

/-! Prefix search without exposing a lower-world value at compile time. -/
def g3Rank (P : G3Term → Bool) : List G3Term → Nat
  | [] => 0
  | t::ts => if P t then 0 else g3Rank P ts+1

def g3Prefix (P : G3Term → Bool) : List G3Term → Nat → Bool
  | [], _ => false
  | _::_, 0 => false
  | t::ts, j+1 => if P t then true else g3Prefix P ts j

def g3At : List G3Term → Nat → Option G3Term
  | [], _ => none
  | t::_, 0 => some t
  | _::ts, i+1 => g3At ts i

theorem g3_at_member : ∀ F i t, g3At F i = some t → t ∈ F
  | [], _, _, h => by cases h
  | z::zs, 0, t, h => by
    have he : z=t := Option.some.inj h
    subst t; exact List.Mem.head zs
  | z::zs, i+1, t, h => List.mem_cons_of_mem z (g3_at_member zs i t h)

theorem g3_at_end : ∀ F, g3At F F.length = none
  | [] => rfl
  | _::ts => g3_at_end ts

theorem g3_rank_le (P : G3Term → Bool) : ∀ F, g3Rank P F ≤ F.length
  | [] => Nat.le_refl _
  | t::ts => by
    have h := g3_rank_le P ts
    cases he : P t with
    | false => simp only [g3Rank,he,Bool.false_eq_true,reduceIte,List.length_cons]; omega
    | true => simp [g3Rank,he]

theorem g3_prefix_rank (P : G3Term → Bool) : ∀ F j, j ≤ F.length →
    (g3Prefix P F j = true ↔ g3Rank P F < j)
  | [], 0, _ => by simp [g3Prefix,g3Rank]
  | [], j+1, h => by simp at h
  | t::ts, 0, _ => by simp [g3Prefix]
  | t::ts, j+1, hj => by
    have h := g3_prefix_rank P ts j (by simp only [List.length_cons] at hj; omega)
    cases he : P t with
    | true => simp [g3Prefix,g3Rank,he]
    | false =>
      simp only [g3Prefix,g3Rank,he,Bool.false_eq_true,reduceIte]
      exact ⟨fun ht => by have hh := h.mp ht; omega,fun ht => h.mpr (by omega)⟩

theorem g3_prefix_take (P : G3Term → Bool) : ∀ F j,
    g3Prefix P F j = (F.take j).any P
  | [], j => by cases j <;> rfl
  | t::ts, 0 => rfl
  | t::ts, j+1 => by
    cases he : P t <;> simp [g3Prefix,he,g3_prefix_take P ts j]

theorem g3_first_rank (ext : RCExternal) (active : List Bool → Nat → Bool)
    (U : List RCAddress) (hs : List MarkerObservation) (b : List Bool) : ∀ F,
    rcFirst ext (active b) U hs (g3Formula F b) =
      (g3At F (g3Rank (g3Test ext active U hs b) F)).map (g3Term b)
  | [] => rfl
  | t::ts => by
    cases he : g3Test ext active U hs b t with
    | false =>
      have hh : rcEligible ext (active b) U hs (g3Term b t) = false := he
      simpa only [g3Formula,List.map_cons,rcFirst,hh,Bool.false_eq_true,reduceIte,g3Rank,he,g3At] using
        g3_first_rank ext active U hs b ts
    | true =>
      have hh : rcEligible ext (active b) U hs (g3Term b t) = true := he
      simp only [g3Formula,List.map_cons,rcFirst,hh,reduceIte,g3Rank,he,g3At,Option.map]

/-- Search an interval [l,l+2^k), using prefix queries at its midpoints.
Only k calls along a path, even if inconsistent answers are imagined. -/
def g3Search (n : Nat) (pref : Nat → BTTree) (cont : Nat → BTTree) : Nat → Nat → BTTree
  | 0, l => cont l
  | k+1, l => g3Bind n (pref (l+2^k))
      (g3Search n pref cont k (l+2^k)) (g3Search n pref cont k l)

theorem g3_search_depth (n d cap : Nat) (pref cont : Nat → BTTree)
    (hp : ∀ j, btDepth (pref j) ≤ d) (hc : ∀ j, btDepth (cont j) ≤ cap) : ∀ k l,
    btDepth (g3Search n pref cont k l) ≤ k*d+cap
  | 0, l => by simpa only [g3Search,Nat.zero_mul,Nat.zero_add] using hc l
  | k+1, l => by
    have h0 := g3_search_depth n d cap pref cont hp hc k (l+2^k)
    have h1 := g3_search_depth n d cap pref cont hp hc k l
    have h := g3_bind_depth n (k*d+cap) _ _ h0 h1 (pref (l+2^k))
    have hd := hp (l+2^k)
    change btDepth (g3Bind n (pref (l+2^k)) (g3Search n pref cont k (l+2^k))
      (g3Search n pref cont k l)) ≤ (k+1)*d+cap
    rw [Nat.succ_mul]
    omega

theorem g3_search_eval (n : Nat) (b : List Bool) (hb : b.length = n) (rank : Nat)
    (pref cont : Nat → BTTree) (hp : ∀ j, btEval (pref j) b = decide (rank < j)) : ∀ k l,
    l ≤ rank → rank < l+2^k → btEval (g3Search n pref cont k l) b = btEval (cont rank) b
  | 0, l, hl, hr => by
    have he : rank=l := by simp only [Nat.pow_zero] at hr; omega
    subst rank; rfl
  | k+1, l, hl, hr => by
    rw [Nat.pow_succ] at hr
    change btEval (g3Bind n (pref (l+2^k)) (g3Search n pref cont k (l+2^k))
      (g3Search n pref cont k l)) b = _
    rw [g3_bind_eval n b hb,hp]
    by_cases he : rank < l+2^k
    · have hv : decide (rank < l+2^k) = true := decide_eq_true he
      rw [hv]
      exact g3_search_eval n b hb rank pref cont hp k l hl he
    · have hv : decide (rank < l+2^k) = false := by simp [he]
      rw [hv]
      exact g3_search_eval n b hb rank pref cont hp k (l+2^k) (by omega) (by omega)

def g3Select (n k M : Nat) (pref cont : Nat → BTTree) : BTTree :=
  g3Bind n (pref M) (.leaf false) (g3Search n (fun j => pref (min j M)) cont k 0)

theorem g3_select_depth (n k M d cap : Nat) (pref cont : Nat → BTTree)
    (hp : ∀ j, j ≤ M → btDepth (pref j) ≤ d)
    (hc : ∀ j, btDepth (cont j) ≤ cap) : btDepth (g3Select n k M pref cont) ≤ (k+1)*d+cap := by
  have h := g3_search_depth n d cap (fun j => pref (min j M)) cont
    (fun j => hp (min j M) (Nat.min_le_right _ _)) hc k 0
  have hb := g3_bind_depth n (k*d+cap) (.leaf false) _ (Nat.zero_le _) h (pref M)
  have hd := hp M (Nat.le_refl _)
  unfold g3Select
  rw [Nat.succ_mul]
  omega

theorem g3_select_eval (n k : Nat) (b : List Bool) (hb : b.length = n) (F : List G3Term)
    (P : G3Term → Bool) (pref cont : Nat → BTTree) (hsize : F.length ≤ 2^k)
    (hp : ∀ j, j ≤ F.length → btEval (pref j) b = g3Prefix P F j) :
    btEval (g3Select n k F.length pref cont) b =
      if g3Rank P F < F.length then btEval (cont (g3Rank P F)) b else false := by
  let rank := g3Rank P F
  have hle : rank ≤ F.length := g3_rank_le P F
  unfold g3Select
  rw [g3_bind_eval n b hb,hp F.length (Nat.le_refl _)]
  by_cases hlt : rank < F.length
  · have ht : g3Prefix P F F.length = true := (g3_prefix_rank P F F.length (Nat.le_refl _)).mpr hlt
    rw [ht]
    have hprefix : ∀ j, btEval (pref (min j F.length)) b = decide (rank < j) := by
      intro j
      rw [hp _ (Nat.min_le_right _ _)]
      have he : rank < min j F.length ↔ rank < j := by
        by_cases hj : j ≤ F.length
        · rw [Nat.min_eq_left hj]
        · rw [Nat.min_eq_right (show F.length ≤ j by omega)]
          exact ⟨fun h => by omega, fun _ => hlt⟩
      have hh := g3_prefix_rank P F (min j F.length) (Nat.min_le_right _ _)
      cases h : g3Prefix P F (min j F.length) with
      | true => exact (decide_eq_true (he.mp (hh.mp h))).symm
      | false =>
        have hn : ¬ rank < j := by
          intro hr
          have htrue := hh.mpr (he.mpr hr)
          rw [h] at htrue; cases htrue
        simp [hn]
    have hs := g3_search_eval n b hb rank (fun j => pref (min j F.length)) cont hprefix k 0
      (Nat.zero_le _) (by omega)
    change (if true then btEval (g3Search n (fun j => pref (min j F.length)) cont k 0) b
      else btEval (.leaf false) b) = _
    simpa only [reduceIte,rank,ite_eq_left hlt] using hs
  · have ht : g3Prefix P F F.length = false := by
      cases h : g3Prefix P F F.length with
      | false => rfl
      | true => exact False.elim (hlt ((g3_prefix_rank P F F.length (Nat.le_refl _)).mp h))
    simp only [ht,Bool.false_eq_true,reduceIte,btEval,rank,ite_eq_right hlt]

/-! Known-address projection is the exact interface for dropping failed
observations from the *compiler* memory. The actual process still records
all misses, and the marker probability proof still conditions on them. -/
theorem g3_visible_same (ext : RCExternal) (hs os : List MarkerObservation)
    (h : tc2SameKnown hs os) (r : Nat) : rcVisible ext hs r = rcVisible ext os r := by
  unfold rcVisible
  rw [h r]

theorem g3_pos_same (ext : RCExternal) (active : Nat → Bool) (hs os : List MarkerObservation)
    (h : tc2SameKnown hs os) (p : RCAddress) : rcPosOk ext active hs p = rcPosOk ext active os p := by
  unfold rcPosOk
  rw [g3_visible_same ext hs os h p.1]

theorem g3_eligible_same (ext : RCExternal) (active : Nat → Bool) (U : List RCAddress)
    (hs os : List MarkerObservation) (h : tc2SameKnown hs os) (t : RCTerm) :
    rcEligible ext active U hs t = rcEligible ext active U os t := by
  have he : rcPosOk ext active hs = rcPosOk ext active os := funext (g3_pos_same ext active hs os h)
  unfold rcEligible
  rw [he,tc2_clear_same U hs os h]

theorem g3_first_same (ext : RCExternal) (active : Nat → Bool) (U : List RCAddress)
    (hs os : List MarkerObservation) (h : tc2SameKnown hs os) : ∀ F,
    rcFirst ext active U hs F = rcFirst ext active U os F
  | [] => rfl
  | t::ts => by
    simp only [rcFirst,g3_eligible_same ext active U hs os h t,g3_first_same ext active U hs os h ts]

def g3After (rows : Nat) (ext : RCExternal) (xs : List Nat)
    (hs : List MarkerObservation) (p : RCAddress) (no hit : BTTree) : BTTree :=
  match rcWorldAction rows ext (fun _ => true) xs hs p with
  | .skip => no
  | .abort => .leaf false
  | .ask => if markerTest p.1 p.2 xs then hit else no

def g3Scan (n rows : Nat) (ext : RCExternal) (xs : List Nat) (kernel : Nat → BTTree)
    (hs : List MarkerObservation) (next : List MarkerObservation → BTTree) : List RCAddress → BTTree
  | [] => .leaf false
  | p::ps =>
    let no := g3Scan n rows ext xs kernel hs next ps
    let yes := g3After rows ext xs hs p no (next (hs++[⟨p.1,p.2,true⟩]))
    g3Bind n (kernel p.1) no yes

theorem g3_after_depth (rows : Nat) (ext : RCExternal) (xs : List Nat)
    (hs : List MarkerObservation) (p : RCAddress) (no hit : BTTree) (cap : Nat)
    (hn : btDepth no ≤ cap) (hh : btDepth hit ≤ cap) :
    btDepth (g3After rows ext xs hs p no hit) ≤ cap := by
  unfold g3After
  cases ha : rcWorldAction rows ext (fun _ => true) xs hs p with
  | skip => exact hn
  | abort => exact Nat.zero_le _
  | ask => cases ht : markerTest p.1 p.2 xs <;> simp [hn,hh]

theorem g3_scan_depth (n rows d cap : Nat) (ext : RCExternal) (xs : List Nat) (kernel : Nat → BTTree)
    (hs : List MarkerObservation) (next : List MarkerObservation → BTTree)
    : ∀ ls,
    (∀ p : RCAddress, p ∈ ls → btDepth (kernel p.1) ≤ d) →
    (∀ p : RCAddress, p ∈ ls → btDepth (next (hs++[⟨p.1,p.2,true⟩])) ≤ cap) →
    btDepth (g3Scan n rows ext xs kernel hs next ls) ≤ ls.length*d+cap
  | [], _, _ => by simp [g3Scan,btDepth]
  | p::ps, hk, hc => by
    have hn := g3_scan_depth n rows d cap ext xs kernel hs next ps
      (fun q h => hk q (List.mem_cons_of_mem p h)) (fun q h => hc q (List.mem_cons_of_mem p h))
    have hh : btDepth (next (hs++[⟨p.1,p.2,true⟩])) ≤ ps.length*d+cap := by
      have h := hc p (List.Mem.head ps)
      omega
    have hy := g3_after_depth rows ext xs hs p _ _ (ps.length*d+cap) hn hh
    have hb := g3_bind_depth n (ps.length*d+cap) _ _ hn hy (kernel p.1)
    have hd := hk p (List.Mem.head ps)
    change btDepth (g3Bind n (kernel p.1) (g3Scan n rows ext xs kernel hs next ps)
      (g3After rows ext xs hs p (g3Scan n rows ext xs kernel hs next ps) (next (hs++[⟨p.1,p.2,true⟩])))) ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

/-- Scanner replay against the original rcScanWorld, which keeps misses.
The continuation receives the compiler's hit-only history on one side and
all actual observations on the other. -/
theorem g3_scan_eval (n rows : Nat) (b : List Bool) (hb : b.length = n)
    (ext : RCExternal) (xs : List Nat) (active : Nat → Bool) (kernel : Nat → BTTree)
    (hs : List MarkerObservation) (next : List MarkerObservation → BTTree)
    (run : List MarkerObservation → Bool) : ∀ ls os,
    tc2SameKnown hs os →
    (∀ p : RCAddress, p ∈ ls → btEval (kernel p.1) b = active p.1) →
    (∀ (p : RCAddress) out, p ∈ ls → tc2SameKnown (hs++[⟨p.1,p.2,true⟩]) out →
      btEval (next (hs++[⟨p.1,p.2,true⟩])) b = run out) →
    btEval (g3Scan n rows ext xs kernel hs next ls) b = rcScanWorld rows ext active xs run ls os
  | [], _, _, _, _ => rfl
  | p::ps, os, hm, hk, hc => by
    let no := g3Scan n rows ext xs kernel hs next ps
    let hit := next (hs++[⟨p.1,p.2,true⟩])
    have hkt : ∀ q : RCAddress, q ∈ ps → btEval (kernel q.1) b = active q.1 :=
      fun q h => hk q (List.mem_cons_of_mem p h)
    have hct : ∀ (q : RCAddress) out, q ∈ ps → tc2SameKnown (hs++[⟨q.1,q.2,true⟩]) out →
        btEval (next (hs++[⟨q.1,q.2,true⟩])) b = run out :=
      fun q out h hrel => hc q out (List.mem_cons_of_mem p h) hrel
    have hn := g3_scan_eval n rows b hb ext xs active kernel hs next run ps os hm hkt hct
    change btEval (g3Bind n (kernel p.1) no (g3After rows ext xs hs p no hit)) b = _
    rw [g3_bind_eval n b hb,hk p (List.Mem.head ps)]
    cases ha : active p.1 with
    | false =>
      simpa only [ha,Bool.false_eq_true,reduceIte,rcScanWorld,rcWorldAction,no] using hn
    | true =>
      have he : rcWorldAction rows ext active xs os p = rcWorldAction rows ext (fun _ => true) xs hs p := by
        simp only [rcWorldAction,ha,reduceIte,hm p.1]
      rw [rcScanWorld,he]
      cases hac : rcWorldAction rows ext (fun _ => true) xs hs p with
      | skip => simpa only [ha,reduceIte,g3After,hac,no] using hn
      | abort => simp only [reduceIte,g3After,hac,btEval]
      | ask =>
        cases ht : markerTest p.1 p.2 xs with
        | true =>
          have hh := hc p (os++[⟨p.1,p.2,true⟩]) (List.Mem.head ps) (tc2_known_snoc hs os ⟨p.1,p.2,true⟩ hm)
          simpa only [ha,reduceIte,g3After,hac,ht,hit] using hh
        | false =>
          have hm' : tc2SameKnown hs (os++[⟨p.1,p.2,false⟩]) :=
            fun r => (hm r).trans ((tc2_known_miss os p r).symm)
          have hh := g3_scan_eval n rows b hb ext xs active kernel hs next run ps _ hm' hkt hct
          simpa only [ha,reduceIte,g3After,hac,ht,Bool.false_eq_true,no] using hh

/-! Compiler contract. The upper skeleton and the provider are fixed
before xs is supplied. The history consists only of successful probes.
The key budget is shared across positive occurrences and hits. -/
abbrev G3PrefixProvider := List RCAddress → List MarkerObservation → Nat → BTTree

def g3Compile (n rows k : Nat) (ext : RCExternal) (F : List G3Term)
    (pref : G3PrefixProvider) (kernel : Nat → BTTree) (xs : List Nat) :
    Nat → List RCAddress → List MarkerObservation → BTTree
  | 0, _, _ => .leaf true
  | s+1, U, hs => g3Select n k F.length (pref U hs) (fun j =>
      match g3At F j with
      | none => .leaf false
      | some t => g3Scan n rows ext xs kernel hs
          (fun out => g3Compile n rows k ext F pref kernel xs s (t.pos++U) out) t.neg)

theorem g3_compile_depth (n rows k d w K : Nat) (C : List RCAddress) (ext : RCExternal) (F : List G3Term)
    (pref : G3PrefixProvider) (kernel : Nat → BTTree) (xs : List Nat)
    (hw : ∀ t, t ∈ F → t.pos.length ≤ w ∧ t.neg.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hp : ∀ U hs, g3KeyOK C U hs → U.length+hs.length ≤ K → ∀ j, j ≤ F.length → btDepth (pref U hs j) ≤ d)
    (hk : ∀ p : RCAddress, p ∈ C → btDepth (kernel p.1) ≤ d) : ∀ s U hs,
    g3KeyOK C U hs → U.length+hs.length+(w+1)*s ≤ K →
      btDepth (g3Compile n rows k ext F pref kernel xs s U hs) ≤ s*((k+1+w)*d)
  | 0, _, _, _, _ => by simp [g3Compile,btDepth]
  | s+1, U, hs, hh, hbudget => by
    have hcont : ∀ j, btDepth (match g3At F j with
      | none => .leaf false
      | some t => g3Scan n rows ext xs kernel hs
          (fun out => g3Compile n rows k ext F pref kernel xs s (t.pos++U) out) t.neg) ≤ w*d+s*((k+1+w)*d) := by
      intro j
      cases ht : g3At F j with
      | none => exact Nat.zero_le _
      | some t =>
        have hmem := g3_at_member F j t ht
        have hwidth := hw t hmem
        have hnext : ∀ p : RCAddress, p ∈ t.neg → btDepth (g3Compile n rows k ext F pref kernel xs s
          (t.pos++U) (hs++[⟨p.1,p.2,true⟩])) ≤ s*((k+1+w)*d) := by
          intro p hpm
          apply g3_compile_depth n rows k d w K C ext F pref kernel xs hw hC hp hk s _ _
            (g3_key_extend C U t.pos hs p hh (fun q hq => hC t hmem q (Or.inl hq)) (hC t hmem p (Or.inr hpm)))
          simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
          rw [Nat.mul_succ] at hbudget
          omega
        have hscan := g3_scan_depth n rows d (s*((k+1+w)*d)) ext xs kernel hs _ t.neg
          (fun p hpm => hk p (hC t hmem p (Or.inr hpm))) hnext
        exact Nat.le_trans hscan (Nat.add_le_add_right (Nat.mul_le_mul_right d hwidth.2) _)
    have hsel := g3_select_depth n k F.length d (w*d+s*((k+1+w)*d)) (pref U hs) _
      (hp U hs hh (by omega)) hcont
    change btDepth (g3Select n k F.length (pref U hs) (fun j =>
      match g3At F j with
      | none => .leaf false
      | some t => g3Scan n rows ext xs kernel hs (fun out => g3Compile n rows k ext F pref kernel xs s (t.pos++U) out) t.neg)) ≤ _
    apply Nat.le_trans hsel
    rw [Nat.succ_mul s ((k+1+w)*d)]
    have he : (k+1+w)*d = (k+1)*d+w*d := Nat.add_mul (k+1) w d
    omega

theorem g3_compile_eval (n rows k w K : Nat) (C : List RCAddress) (b : List Bool) (hb : b.length = n)
    (ext : RCExternal) (active : List Bool → Nat → Bool) (F : List G3Term)
    (pref : G3PrefixProvider) (kernel : Nat → BTTree) (xs : List Nat)
    (hsize : F.length ≤ 2^k) (hw : ∀ t, t ∈ F → t.pos.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hp : ∀ U hs, g3KeyOK C U hs → U.length+hs.length ≤ K → ∀ j, j ≤ F.length →
      btEval (pref U hs j) b = g3Prefix (g3Test ext active U hs b) F j)
    (hk : ∀ p : RCAddress, p ∈ C → btEval (kernel p.1) b = active b p.1) : ∀ s U hs os,
    g3KeyOK C U hs → U.length+hs.length+(w+1)*s ≤ K → tc2SameKnown hs os →
    btEval (g3Compile n rows k ext F pref kernel xs s U hs) b =
      rcWorld rows ext (active b) (g3Formula F b) xs s U os
  | 0, _, _, _, _, _, _ => rfl
  | s+1, U, hs, os, hh, hbudget, hm => by
    let P := g3Test ext active U hs b
    let rank := g3Rank P F
    let cont : Nat → BTTree := fun j => match g3At F j with
      | none => .leaf false
      | some t => g3Scan n rows ext xs kernel hs (fun out => g3Compile n rows k ext F pref kernel xs s (t.pos++U) out) t.neg
    have hsel := g3_select_eval n k b hb F P (pref U hs) cont hsize (hp U hs hh (by omega))
    have hfirst := g3_first_rank ext active U hs b F
    rw [g3_first_same ext (active b) U hs os hm] at hfirst
    change rcFirst ext (active b) U os (g3Formula F b) = (g3At F rank).map (g3Term b) at hfirst
    change btEval (g3Select n k F.length (pref U hs) cont) b = _
    rw [hsel]
    change (if rank < F.length then btEval (cont rank) b else false) = _
    by_cases hlt : rank < F.length
    · rw [ite_eq_left hlt]
      cases ht : g3At F rank with
      | none => simp only [cont,ht,btEval,rcWorld,hfirst,Option.map]
      | some t =>
        have hmem := g3_at_member F rank t ht
        have hwidth := hw t hmem
        let next := fun out => g3Compile n rows k ext F pref kernel xs s (t.pos++U) out
        let run := fun out => rcWorld rows ext (active b) (g3Formula F b) xs s (t.pos++U) out
        have hnext : ∀ (p : RCAddress) out, p ∈ t.neg → tc2SameKnown (hs++[⟨p.1,p.2,true⟩]) out →
            btEval (next (hs++[⟨p.1,p.2,true⟩])) b = run out := by
          intro p out hpm hrel
          apply g3_compile_eval n rows k w K C b hb ext active F pref kernel xs hsize hw hC hp hk s _ _ out
            (g3_key_extend C U t.pos hs p hh (fun q hq => hC t hmem q (Or.inl hq)) (hC t hmem p (Or.inr hpm))) _ hrel
          simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
          rw [Nat.mul_succ] at hbudget
          omega
        have hscan := g3_scan_eval n rows b hb ext xs (active b) kernel hs next run t.neg os hm
          (fun p hpm => hk p (hC t hmem p (Or.inr hpm))) hnext
        simpa only [cont,ht,rcWorld,hfirst,Option.map,g3Term,next,run] using hscan
    · have he : rank = F.length := by have hle : rank ≤ F.length := g3_rank_le P F; omega
      have ht : g3At F rank = none := by rw [he]; exact g3_at_end F
      simp only [ite_eq_right hlt,rcWorld,hfirst,ht,Option.map]

/-- Exact semantic provider contract for a fixed formula and accessible
snapshot. All admissible key histories are bounded and hit-only. No xs
argument is available to the provider. -/
def g3ProviderOK (n k d w s : Nat) (C : List RCAddress) (ext : RCExternal) (active : List Bool → Nat → Bool)
    (F : List G3Term) (pref : G3PrefixProvider) (kernel : Nat → BTTree) : Prop :=
  F.length ≤ 2^k ∧ (∀ t, t ∈ F → t.pos.length ≤ w ∧ t.neg.length ≤ w) ∧
  (∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C) ∧
  (∀ U hs, g3KeyOK C U hs → U.length+hs.length ≤ (w+1)*s → ∀ j, j ≤ F.length →
    btDepth (pref U hs j) ≤ d ∧ ∀ b, b.length = n →
      btEval (pref U hs j) b = g3Prefix (g3Test ext active U hs b) F j) ∧
  (∀ p : RCAddress, p ∈ C → btDepth (kernel p.1) ≤ d ∧ ∀ b, b.length = n → btEval (kernel p.1) b = active b p.1)

theorem g3_compiled_hd_hsem (n rows k d w s : Nat) (C : List RCAddress) (ext : RCExternal)
    (active : List Bool → Nat → Bool) (F : List G3Term) (pref : G3PrefixProvider) (kernel : Nat → BTTree)
    (hp : g3ProviderOK n k d w s C ext active F pref kernel) (xs : List Nat) :
    btDepth (g3Compile n rows k ext F pref kernel xs s [] []) ≤ s*((k+1+w)*d) ∧
    (∀ b, b.length = n → btEval (g3Compile n rows k ext F pref kernel xs s [] []) b =
      rcWorld rows ext (active b) (g3Formula F b) xs s [] []) := by
  obtain ⟨hsize,hw,hC,hpref,hkernel⟩ := hp
  have hh : g3KeyOK C [] [] := ⟨fun _ h => False.elim (List.not_mem_nil h),fun _ h => False.elim (List.not_mem_nil h)⟩
  have hb : ([] : List RCAddress).length+([] : List MarkerObservation).length+(w+1)*s ≤ (w+1)*s := by simp
  refine ⟨g3_compile_depth n rows k d w ((w+1)*s) C ext F pref kernel xs hw hC
    (fun U hs hh hb j hj => (hpref U hs hh hb j hj).1) (fun p h => (hkernel p h).1) s [] [] hh hb,?_⟩
  intro b hlen
  exact g3_compile_eval n rows k w ((w+1)*s) C b hlen ext active F pref kernel xs hsize
    (fun t ht => (hw t ht).1) hC (fun U hs hh hb j hj => (hpref U hs hh hb j hj).2 b hlen)
    (fun p h => (hkernel p h).2 b hlen) s [] [] [] hh hb (fun _ => rfl)

theorem g3_compiled_lemma43 (n k d w s L : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (ds : MarkerDomains) (C : List RCAddress) (ext : RCExternal) (active : List Bool → Nat → Bool) (F : List G3Term)
    (pref : G3PrefixProvider) (kernel : Nat → BTTree) (hp : g3ProviderOK n k d w s C ext active F pref kernel)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length) :
    L^s * massSum (fun xs => tcBoolMass (4*((k+1+w)*d)-1) 1 n
      (btReach n (g3Compile n ds.length k ext F pref kernel xs s [] []))) (markerWorlds ds) ≤
      (4*w)^s*(4*((k+1+w)*d))^n*markerCount ds := by
  have hA : 0 < (k+1+w)*d := Nat.mul_pos (by omega) hd
  have hwidth : ∀ b, b ∈ finiteWords [false,true] n → ∀ t, t ∈ g3Formula F b → t.neg.length ≤ w := by
    intro b _ t ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp ht
    subst t
    exact (hp.2.1 u hu).2
  exact bt_marker_lemma43 ((k+1+w)*d) n L w s hA hm ds ext active (g3Formula F)
    (fun xs => g3Compile n ds.length k ext F pref kernel xs s [] []) hn hL hwidth
    (fun xs _ => (g3_compiled_hd_hsem n ds.length k d w s C ext active F pref kernel hp xs).1)
    (fun xs _ b hb => (g3_compiled_hd_hsem n ds.length k d w s C ext active F pref kernel hp xs).2 b
      ((finiteWords_mem [false,true] n b).mp hb).1)

end GlobalSingletonEncoding

/-! Finite family construction. A tagged word with K slots represents
positive memory and successful observations. Padding is explicit. It
contains unrealizable states too. Repetitions of keys are harmless. -/
namespace GlobalSingletonEncoding

abbrev G3WordSymbol := Option (Bool × RCAddress)
abbrev G3Key := List RCAddress × List RCAddress
abbrev G3Request := Sum Nat (G3Key × Nat)

def g3Alphabet (C : List RCAddress) : List G3WordSymbol :=
  none :: (C.map (fun p => some (false,p)) ++ C.map (fun p => some (true,p)))

def g3Decode : List G3WordSymbol → G3Key
  | [] => ([],[])
  | none::zs => g3Decode zs
  | some (false,p)::zs => (p::(g3Decode zs).1,(g3Decode zs).2)
  | some (true,p)::zs => ((g3Decode zs).1,p::(g3Decode zs).2)

def g3HistPairs (hs : List MarkerObservation) : List RCAddress := hs.map (fun o => (o.row,o.addr))
def g3History (H : List RCAddress) : List MarkerObservation := H.map (fun p => ⟨p.1,p.2,true⟩)

theorem g3_history_roundtrip : ∀ hs, g3Hits hs → g3History (g3HistPairs hs) = hs
  | [], _ => rfl
  | o::os, h => by
    have he := h o (List.Mem.head os)
    have ht := g3_history_roundtrip os (fun p hp => h p (List.mem_cons_of_mem o hp))
    have ho : (⟨o.row,o.addr,true⟩ : MarkerObservation) = o := by
      cases o with
      | mk r a b =>
        change b = true at he
        subst b; rfl
    change (⟨o.row,o.addr,true⟩ : MarkerObservation)::g3History (g3HistPairs os) = o::os
    rw [ho,ht]

theorem g3_decode_padding : ∀ k, g3Decode (List.replicate k (none : G3WordSymbol)) = ([],[])
  | 0 => rfl
  | k+1 => by
    change g3Decode (List.replicate k (none : G3WordSymbol)) = ([],[])
    exact g3_decode_padding k

theorem g3_pad_member (a : G3WordSymbol) : ∀ k,
    a ∈ List.replicate k (none : G3WordSymbol) → a = none
  | 0, h => by cases h
  | k+1, h => by
    have hm : a ∈ (none : G3WordSymbol)::List.replicate k none := by
      simpa [List.replicate] using h
    rcases List.mem_cons.mp hm with he | ht
    · exact he
    · exact g3_pad_member a k ht

theorem g3_decode_hits (padding : List G3WordSymbol) (h : g3Decode padding = ([],[])) : ∀ H : List RCAddress,
    g3Decode (H.map (fun p => some (true,p)) ++ padding) = ([],H)
  | [] => h
  | p::ps => by
    simp only [List.map_cons,List.cons_append,g3Decode,g3_decode_hits padding h ps]

theorem g3_decode_positive (tail : List G3WordSymbol) (H : List RCAddress)
    (h : g3Decode tail = ([],H)) : ∀ U : List RCAddress,
    g3Decode (U.map (fun p => some (false,p)) ++ tail) = (U,H)
  | [] => h
  | p::ps => by
    simp only [List.map_cons,List.cons_append,g3Decode,g3_decode_positive tail H h ps]

def g3Keys (C : List RCAddress) (K : Nat) : List G3Key :=
  (finiteWords (g3Alphabet C) K).map g3Decode

theorem g3_keys_cover (C U H : List RCAddress) (K : Nat)
    (hu : ∀ p, p ∈ U → p ∈ C) (hh : ∀ p, p ∈ H → p ∈ C)
    (hb : U.length+H.length ≤ K) : (U,H) ∈ g3Keys C K := by
  let pad : List G3WordSymbol := List.replicate (K-(U.length+H.length)) none
  let tail := H.map (fun p => some (true,p)) ++ pad
  let word := U.map (fun p => some (false,p)) ++ tail
  have hl : word.length = K := by
    simp only [word,tail,pad,List.length_append,List.length_map,List.length_replicate]
    omega
  have hletters : ∀ a, a ∈ word → a ∈ g3Alphabet C := by
    intro a ha
    change a ∈ U.map (fun p => some (false,p)) ++ (H.map (fun p => some (true,p)) ++ pad) at ha
    rcases List.mem_append.mp ha with hp | ht
    · obtain ⟨x,hx,he⟩ := List.mem_map.mp hp
      subst a
      exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,hu x hx,rfl⟩)))
    · rcases List.mem_append.mp ht with hh' | hpad
      · obtain ⟨x,hx,he⟩ := List.mem_map.mp hh'
        subst a
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x,hh x hx,rfl⟩)))
      · have he : a = none := g3_pad_member a _ hpad
        subst a
        exact List.Mem.head _
  have hw := (finiteWords_mem (g3Alphabet C) K word).mpr ⟨hl,hletters⟩
  have hd : g3Decode word = (U,H) :=
    g3_decode_positive tail H (g3_decode_hits pad (g3_decode_padding _) H) U
  exact List.mem_map.mpr ⟨word,hw,hd⟩

theorem g3_alphabet_length (C : List RCAddress) : (g3Alphabet C).length = 2*C.length+1 := by
  simp only [g3Alphabet,List.length_cons,List.length_append,List.length_map]
  omega

theorem g3_keys_length (C : List RCAddress) (K : Nat) : (g3Keys C K).length = (2*C.length+1)^K := by
  rw [g3Keys,List.length_map,finiteWords_length,g3_alphabet_length]

def g3Requests (C : List RCAddress) (K M : Nat) : List G3Request :=
  C.map (fun p => .inl p.1) ++ (pairUniverse (g3Keys C K) (digitAlphabet (M+1))).map Sum.inr

theorem g3_pair_length {α β : Type} : ∀ (xs : List α) (ys : List β),
    (pairUniverse xs ys).length = xs.length*ys.length
  | [], _ => by simp [pairUniverse]
  | x::xs, ys => by
    simp only [pairUniverse,List.length_append,List.length_map,g3_pair_length xs ys,List.length_cons,Nat.succ_mul]
    omega

theorem g3_requests_length (C : List RCAddress) (K M : Nat) :
    (g3Requests C K M).length = C.length+(2*C.length+1)^K*(M+1) := by
  simp only [g3Requests,List.length_append,List.length_map,g3_pair_length,g3_keys_length,digitAlphabet_length]

theorem g3_request_prefix (C U : List RCAddress) (hs : List MarkerObservation) (K M j : Nat)
    (hkey : g3KeyOK C U hs) (hb : U.length+hs.length ≤ K) (hj : j ≤ M) :
    Sum.inr ((U,g3HistPairs hs),j) ∈ g3Requests C K M := by
  have hh : ∀ p, p ∈ g3HistPairs hs → p ∈ C := by
    intro p hp
    obtain ⟨o,ho,he⟩ := List.mem_map.mp hp
    rw [← he]
    exact (hkey.2 o ho).2
  have hk : (U,g3HistPairs hs) ∈ g3Keys C K := g3_keys_cover C U (g3HistPairs hs) K hkey.1 hh
    (by simpa only [g3HistPairs,List.length_map] using hb)
  have hpair := pairUniverse_mem (g3Keys C K) (digitAlphabet (M+1)) (U,g3HistPairs hs) j hk
    ((digitAlphabet_mem (M+1) j).mpr (by omega))
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,hpair,rfl⟩))

theorem g3_request_kernel (C : List RCAddress) (K M : Nat) (p : RCAddress) (hp : p ∈ C) :
    Sum.inl p.1 ∈ g3Requests C K M :=
  List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩))

/-- Exact predeclared lower predicate associated with a request. No hidden
world parameter occurs here; only accessible data and hypothetical memory. -/
def g3Predicate (ext : RCExternal) (active : List Bool → Nat → Bool) (F : List G3Term) :
    G3Request → List Bool → Bool
  | .inl r, b => active b r
  | .inr ((U,H),j), b => g3Prefix (g3Test ext active U (g3History H) b) F j

abbrev G3Table := List (G3Request × BTTree)

def g3Lookup (req : G3Request) : G3Table → BTTree
  | [] => .leaf false
  | (q,T)::ts => if req=q then T else g3Lookup req ts

def g3TreeOK (n d : Nat) (P : List Bool → Bool) (T : BTTree) : Prop :=
  btDepth T ≤ d ∧ ∀ b, b.length = n → btEval T b = P b

/-- Finite existence elimination builds a common table before the hidden
world is chosen; no global selection principle is needed. -/
theorem g3_table_exists (n d : Nat) (P : G3Request → List Bool → Bool) : ∀ (reqs : List G3Request),
    (∀ r, r ∈ reqs → ∃ T, g3TreeOK n d (P r) T) →
    ∃ tab : G3Table, ∀ r, r ∈ reqs → g3TreeOK n d (P r) (g3Lookup r tab)
  | [], _ => ⟨[],fun _ h => False.elim (List.not_mem_nil h)⟩
  | q::qs, h => by
    obtain ⟨T,hT⟩ := h q (List.Mem.head qs)
    obtain ⟨tab,htab⟩ := g3_table_exists n d P qs (fun r hr => h r (List.mem_cons_of_mem q hr))
    refine ⟨(q,T)::tab,?_⟩
    intro r hr
    by_cases he : r=q
    · subst r
      simpa [g3Lookup] using hT
    · have hmem : r ∈ qs := by
        rcases List.mem_cons.mp hr with hh | ht
        · exact False.elim (he hh)
        · exact ht
      simpa only [g3Lookup,ite_eq_right he] using htab r hmem

def g3TablePrefix (tab : G3Table) : G3PrefixProvider :=
  fun U hs j => g3Lookup (.inr ((U,g3HistPairs hs),j)) tab

def g3TableKernel (tab : G3Table) : Nat → BTTree := fun r => g3Lookup (.inl r) tab

theorem g3_provider_from_family (n k d w s : Nat) (C : List RCAddress) (ext : RCExternal)
    (active : List Bool → Nat → Bool) (F : List G3Term)
    (hsize : F.length ≤ 2^k)
    (hw : ∀ t, t ∈ F → t.pos.length ≤ w ∧ t.neg.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hfamily : ∀ req, req ∈ g3Requests C ((w+1)*s) F.length → ∃ T,
      g3TreeOK n d (g3Predicate ext active F req) T) :
    ∃ tab : G3Table, g3ProviderOK n k d w s C ext active F (g3TablePrefix tab) (g3TableKernel tab) := by
  obtain ⟨tab,htab⟩ := g3_table_exists n d (g3Predicate ext active F) _ hfamily
  refine ⟨tab,hsize,hw,hC,?_,?_⟩
  · intro U hs hkey hb j hj
    have h := htab (.inr ((U,g3HistPairs hs),j)) (g3_request_prefix C U hs ((w+1)*s) F.length j hkey hb hj)
    have he := g3_history_roundtrip hs (fun o ho => (hkey.2 o ho).1)
    change btDepth (g3TablePrefix tab U hs j) ≤ d ∧ ∀ b, b.length = n →
      btEval (g3TablePrefix tab U hs j) b = g3Prefix (g3Test ext active U (g3History (g3HistPairs hs)) b) F j at h
    rw [he] at h
    exact h
  · intro p hp
    exact htab (.inl p.1) (g3_request_kernel C ((w+1)*s) F.length p hp)

/-- Both former premises are derived from one finite family, with the
existential table fixed outside the universal hidden-world quantifier. -/
theorem g3_family_hd_hsem (n rows k d w s : Nat) (C : List RCAddress) (ext : RCExternal)
    (active : List Bool → Nat → Bool) (F : List G3Term)
    (hsize : F.length ≤ 2^k)
    (hw : ∀ t, t ∈ F → t.pos.length ≤ w ∧ t.neg.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hfamily : ∀ req, req ∈ g3Requests C ((w+1)*s) F.length → ∃ T,
      g3TreeOK n d (g3Predicate ext active F req) T) :
    ∃ tab : G3Table, ∀ xs : List Nat,
      btDepth (g3Compile n rows k ext F (g3TablePrefix tab) (g3TableKernel tab) xs s [] []) ≤ s*((k+1+w)*d) ∧
      (∀ b, b.length = n → btEval (g3Compile n rows k ext F (g3TablePrefix tab) (g3TableKernel tab) xs s [] []) b =
        rcWorld rows ext (active b) (g3Formula F b) xs s [] []) := by
  obtain ⟨tab,htab⟩ := g3_provider_from_family n k d w s C ext active F hsize hw hC hfamily
  exact ⟨tab,fun xs => g3_compiled_hd_hsem n rows k d w s C ext active F _ _ htab xs⟩

/-- Application to Lemma 4.3. The same table works for every hidden world;
no separate depth or semantic promise on the compiled trees is assumed. -/
theorem g3_family_lemma43 (n k d w s L : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (ds : MarkerDomains) (C : List RCAddress) (ext : RCExternal) (active : List Bool → Nat → Bool) (F : List G3Term)
    (hsize : F.length ≤ 2^k)
    (hw : ∀ t, t ∈ F → t.pos.length ≤ w ∧ t.neg.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hfamily : ∀ req, req ∈ g3Requests C ((w+1)*s) F.length → ∃ T,
      g3TreeOK n d (g3Predicate ext active F req) T)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length) :
    ∃ tab : G3Table, L^s * massSum (fun xs => tcBoolMass (4*((k+1+w)*d)-1) 1 n
      (btReach n (g3Compile n ds.length k ext F (g3TablePrefix tab) (g3TableKernel tab) xs s [] [])))
      (markerWorlds ds) ≤ (4*w)^s*(4*((k+1+w)*d))^n*markerCount ds := by
  obtain ⟨tab,htab⟩ := g3_provider_from_family n k d w s C ext active F hsize hw hC hfamily
  exact ⟨tab,g3_compiled_lemma43 n k d w s L hd hm ds C ext active F _ _ htab hn hL⟩

/-! Use the separately verified semantics-only adapter to identify the
probability event in the original rcWorld, without mentioning a tree in
its definition. This is the upper-side event for the later Event-A bridge. -/
def g3Fits : List Bool → List Bool → Bool
  | [], [] => true
  | m::ms, b::bs => ((!b) || m) && g3Fits ms bs
  | _, _ => false

theorem g3_fits_spec : ∀ mask b, g3Fits mask b = true ↔ tcCubeFits mask b
  | [], [] => by simp [g3Fits,tcCubeFits]
  | [], _::_ => by simp [g3Fits,tcCubeFits]
  | _::_, [] => by simp [g3Fits,tcCubeFits]
  | m::ms, b::bs => by
    cases m <;> cases b <;> simp [g3Fits,tcCubeFits,g3_fits_spec ms bs]

def g3ReachProcess (n rows : Nat) (ext : RCExternal) (active : List Bool → Nat → Bool)
    (F : List G3Term) (xs : List Nat) (s : Nat) (mask : List Bool) : Bool :=
  (finiteWords [false,true] n).any (fun b => g3Fits mask b &&
    rcWorld rows ext (active b) (g3Formula F b) xs s [] [])

theorem g3_process_reach_spec (n rows : Nat) (ext : RCExternal) (active : List Bool → Nat → Bool)
    (F : List G3Term) (xs : List Nat) (s : Nat) (mask : List Bool) (hl : mask.length = n) :
    g3ReachProcess n rows ext active F xs s mask = true ↔ ∃ b,
      tcCubeFits mask b ∧ rcWorld rows ext (active b) (g3Formula F b) xs s [] [] = true := by
  unfold g3ReachProcess
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b,_,h⟩
    obtain ⟨hm,hr⟩ := (tc2_and_spec _ _).mp h
    exact ⟨b,(g3_fits_spec mask b).mp hm,hr⟩
  · rintro ⟨b,hfit,hr⟩
    have hlen := (bt_cube_length mask b hfit).trans hl
    have hw : b ∈ finiteWords [false,true] n := (finiteWords_mem [false,true] n b).mpr
      ⟨hlen,fun x _ => by cases x <;> simp⟩
    exact ⟨b,hw,(tc2_and_spec _ _).mpr ⟨(g3_fits_spec mask b).mpr hfit,hr⟩⟩

theorem g3_compiled_event (n rows k d w s : Nat) (C : List RCAddress) (ext : RCExternal)
    (active : List Bool → Nat → Bool) (F : List G3Term) (pref : G3PrefixProvider) (kernel : Nat → BTTree)
    (hp : g3ProviderOK n k d w s C ext active F pref kernel) (xs : List Nat) (mask : List Bool)
    (hl : mask.length = n) :
    btReach n (g3Compile n rows k ext F pref kernel xs s [] []) mask =
      g3ReachProcess n rows ext active F xs s mask := by
  have h := Cycle02Controls.bt_process_reach_iff n (g3Compile n rows k ext F pref kernel xs s [] [])
    (fun b => rcWorld rows ext (active b) (g3Formula F b) xs s [] [])
    (g3_compiled_hd_hsem n rows k d w s C ext active F pref kernel hp xs).2 mask hl
  have he := h.trans (g3_process_reach_spec n rows ext active F xs s mask hl).symm
  cases ht : btReach n (g3Compile n rows k ext F pref kernel xs s [] []) mask with
  | true => exact (he.mp ht).symm
  | false =>
    cases hr : g3ReachProcess n rows ext active F xs s mask with
    | false => rfl
    | true => have hf := he.mpr hr; rw [ht] at hf; cases hf

/-- Concrete probability of the existential restricted process. The
compiled trees and their depth and replay obligations are eliminated from
the public inequality; the induction hypothesis on the finite lower family
is the remaining material premise. -/
theorem g3_family_process_bound (n k d w s L : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (ds : MarkerDomains) (C : List RCAddress) (ext : RCExternal) (active : List Bool → Nat → Bool) (F : List G3Term)
    (hsize : F.length ≤ 2^k)
    (hw : ∀ t, t ∈ F → t.pos.length ≤ w ∧ t.neg.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hfamily : ∀ req, req ∈ g3Requests C ((w+1)*s) F.length → ∃ T,
      g3TreeOK n d (g3Predicate ext active F req) T)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length) :
    L^s * massSum (fun xs => tcBoolMass (4*((k+1+w)*d)-1) 1 n
      (g3ReachProcess n ds.length ext active F xs s)) (markerWorlds ds) ≤
      (4*w)^s*(4*((k+1+w)*d))^n*markerCount ds := by
  obtain ⟨tab,htab⟩ := g3_provider_from_family n k d w s C ext active F hsize hw hC hfamily
  have h := g3_compiled_lemma43 n k d w s L hd hm ds C ext active F _ _ htab hn hL
  have he : massSum (fun xs => tcBoolMass (4*((k+1+w)*d)-1) 1 n
        (btReach n (g3Compile n ds.length k ext F (g3TablePrefix tab) (g3TableKernel tab) xs s [] [])))
        (markerWorlds ds) = massSum (fun xs => tcBoolMass (4*((k+1+w)*d)-1) 1 n
        (g3ReachProcess n ds.length ext active F xs s)) (markerWorlds ds) := by
    apply massSum_congr
    intro xs _
    unfold tcBoolMass
    apply massSum_congr
    intro mask hmask
    rw [g3_compiled_event n ds.length k d w s C ext active F _ _ htab xs mask
      ((finiteWords_mem [false,true] n mask).mp hmask).1]
  rw [he] at h
  exact h

#print axioms g3_key_extend
#print axioms g3_read_in_range
#print axioms g3_read_out_of_range
#print axioms g3_bind_eval
#print axioms g3_bind_depth
#print axioms g3_at_member
#print axioms g3_at_end
#print axioms g3_rank_le
#print axioms g3_prefix_rank
#print axioms g3_prefix_take
#print axioms g3_first_rank
#print axioms g3_search_depth
#print axioms g3_search_eval
#print axioms g3_select_depth
#print axioms g3_select_eval
#print axioms g3_visible_same
#print axioms g3_pos_same
#print axioms g3_eligible_same
#print axioms g3_first_same
#print axioms g3_after_depth
#print axioms g3_scan_depth
#print axioms g3_scan_eval
#print axioms g3_compile_depth
#print axioms g3_compile_eval
#print axioms g3_compiled_hd_hsem
#print axioms g3_compiled_lemma43
#print axioms g3_history_roundtrip
#print axioms g3_decode_padding
#print axioms g3_pad_member
#print axioms g3_decode_hits
#print axioms g3_decode_positive
#print axioms g3_keys_cover
#print axioms g3_alphabet_length
#print axioms g3_keys_length
#print axioms g3_pair_length
#print axioms g3_requests_length
#print axioms g3_request_prefix
#print axioms g3_request_kernel
#print axioms g3_table_exists
#print axioms g3_provider_from_family
#print axioms g3_family_hd_hsem
#print axioms g3_family_lemma43

#print axioms g3_fits_spec
#print axioms g3_process_reach_spec
#print axioms g3_compiled_event
#print axioms g3_family_process_bound

end GlobalSingletonEncoding


/-! G3b: symbolic lower DNF substitution. The valuation represents lower
oracle bits, not directly independent base bits. Its tower realization and
probabilistic induction belong to G4. Keep tagged keys, including off-path
keys: no quotient by union memory is assumed. -/
namespace GlobalSingletonEncoding

abbrev G3BLit := Nat × Bool
abbrev G3BConj := List G3BLit
abbrev G3BDNF := List G3BConj

def g3bLit (v : Nat → Bool) (l : G3BLit) : Bool := decide (v l.1 = l.2)
def g3bConj (v : Nat → Bool) (t : G3BConj) : Bool := t.all (g3bLit v)
def g3bEval (v : Nat → Bool) (F : G3BDNF) : Bool := F.any (g3bConj v)
def g3bWidth (F : G3BDNF) (w : Nat) : Prop := ∀ t, t ∈ F → t.length ≤ w

theorem g3b_bool_eq (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem g3b_eval_spec (v : Nat → Bool) (F : G3BDNF) :
    g3bEval v F = true ↔ ∃ t, t ∈ F ∧ g3bConj v t = true := by
  unfold g3bEval
  exact List.any_eq_true

theorem g3b_eval_append (v : Nat → Bool) (F G : G3BDNF) :
    g3bEval v (F++G) = (g3bEval v F || g3bEval v G) := by
  unfold g3bEval
  exact List.any_append

theorem g3b_conj_append (v : Nat → Bool) (t u : G3BConj) :
    g3bConj v (t++u) = (g3bConj v t && g3bConj v u) := by
  unfold g3bConj
  exact List.all_append

theorem g3b_eval_single (v : Nat → Bool) (t : G3BConj) : g3bEval v [t] = g3bConj v t := by
  cases h : g3bConj v t <;> simp [g3bEval,h]

def g3bAnd : G3BDNF → G3BDNF → G3BDNF
  | [], _ => []
  | t::ts, G => G.map (fun u => t++u) ++ g3bAnd ts G

theorem g3b_and_member : ∀ (F G : G3BDNF) t,
    t ∈ g3bAnd F G ↔ ∃ f, f ∈ F ∧ ∃ g, g ∈ G ∧ t = f++g
  | [], _, _ => by simp [g3bAnd]
  | f::fs, G, t => by
    change t ∈ G.map (fun u => f++u) ++ g3bAnd fs G ↔ _
    constructor
    · intro h
      rcases List.mem_append.mp h with hl | hr
      · obtain ⟨g,hg,he⟩ := List.mem_map.mp hl
        exact ⟨f,List.Mem.head fs,g,hg,he.symm⟩
      · obtain ⟨u,hu,g,hg,he⟩ := (g3b_and_member fs G t).mp hr
        exact ⟨u,List.mem_cons_of_mem f hu,g,hg,he⟩
    · rintro ⟨u,hu,g,hg,he⟩
      rcases List.mem_cons.mp hu with eq | ht
      · subst u
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨g,hg,he.symm⟩))
      · exact List.mem_append.mpr (Or.inr ((g3b_and_member fs G t).mpr ⟨u,ht,g,hg,he⟩))

theorem g3b_and_eval (v : Nat → Bool) (F G : G3BDNF) :
    g3bEval v (g3bAnd F G) = (g3bEval v F && g3bEval v G) := by
  apply g3b_bool_eq
  rw [tc2_and_spec]
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := (g3b_eval_spec v _).mp h
    obtain ⟨f,hf,g,hg,eq⟩ := (g3b_and_member F G t).mp ht
    rw [eq,g3b_conj_append] at he
    obtain ⟨ha,hb⟩ := (tc2_and_spec _ _).mp he
    exact ⟨(g3b_eval_spec v F).mpr ⟨f,hf,ha⟩,(g3b_eval_spec v G).mpr ⟨g,hg,hb⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨f,hf,hfv⟩ := (g3b_eval_spec v F).mp ha
    obtain ⟨g,hg,hgv⟩ := (g3b_eval_spec v G).mp hb
    refine (g3b_eval_spec v _).mpr ⟨f++g,(g3b_and_member F G _).mpr ⟨f,hf,g,hg,rfl⟩,?_⟩
    rw [g3b_conj_append,hfv,hgv] <;> rfl

theorem g3b_and_width (F G : G3BDNF) (a b : Nat) (hF : g3bWidth F a) (hG : g3bWidth G b) :
    g3bWidth (g3bAnd F G) (a+b) := by
  intro t ht
  obtain ⟨f,hf,g,hg,he⟩ := (g3b_and_member F G t).mp ht
  rw [he,List.length_append]
  exact Nat.add_le_add (hF f hf) (hG g hg)

theorem g3b_width_mono (F : G3BDNF) (a b : Nat) (ha : a ≤ b) (h : g3bWidth F a) : g3bWidth F b :=
  fun t ht => Nat.le_trans (h t ht) ha

theorem g3b_width_append (F G : G3BDNF) (w : Nat) (hF : g3bWidth F w) (hG : g3bWidth G w) :
    g3bWidth (F++G) w := by
  intro t ht
  rcases List.mem_append.mp ht with hl | hr
  · exact hF t hl
  · exact hG t hr

structure G3BSymbolicTerm where
  lower : G3BConj
  pos : List RCAddress
  neg : List RCAddress

def g3bTerm (val : List Bool → Nat → Bool) (t : G3BSymbolicTerm) : G3Term :=
  ⟨fun b => g3bConj (val b) t.lower,t.pos,t.neg⟩
def g3bFormula (val : List Bool → Nat → Bool) (F : List G3BSymbolicTerm) : List G3Term := F.map (g3bTerm val)
def g3bActive (val : List Bool → Nat → Bool) (K : Nat → G3BDNF) (b : List Bool) (r : Nat) : Bool :=
  g3bEval (val b) (K r)

-- Only public addresses and the hypothetical hit history decide visibility.
def g3bPos (ext : RCExternal) (hs : List MarkerObservation) (K : Nat → G3BDNF) : List RCAddress → G3BDNF
  | [] => [[]]
  | p::ps => if rcVisible ext hs p.1 = some p.2 then g3bAnd (K p.1) (g3bPos ext hs K ps) else []

theorem g3b_pos_eval (ext : RCExternal) (hs : List MarkerObservation) (K : Nat → G3BDNF) (v : Nat → Bool) :
    ∀ ps, g3bEval v (g3bPos ext hs K ps) = ps.all (rcPosOk ext (fun r => g3bEval v (K r)) hs)
  | [] => rfl
  | p::ps => by
    by_cases h : rcVisible ext hs p.1 = some p.2
    · have he := g3b_pos_eval ext hs K v ps
      simp [g3bPos,h,g3b_and_eval,he,rcPosOk]
    · simp [g3bPos,h,g3bEval,rcPosOk]

theorem g3b_pos_width (ext : RCExternal) (hs : List MarkerObservation) (K : Nat → G3BDNF) (T : Nat)
    (hK : ∀ r, g3bWidth (K r) T) : ∀ ps, g3bWidth (g3bPos ext hs K ps) (ps.length*T)
  | [] => by
    intro t ht
    have he : t = [] := by simpa [g3bPos] using ht
    subst t
    exact Nat.zero_le _
  | p::ps => by
    by_cases h : rcVisible ext hs p.1 = some p.2
    · have hw := g3b_and_width _ _ T (ps.length*T) (hK p.1) (g3b_pos_width ext hs K T hK ps)
      simpa only [g3bPos,ite_eq_left h,List.length_cons,Nat.succ_mul,Nat.add_comm] using hw
    · rw [g3bPos,ite_eq_right h]
      intro t ht; cases ht

def g3bExpand (ext : RCExternal) (U : List RCAddress) (hs : List MarkerObservation) (K : Nat → G3BDNF) (t : G3BSymbolicTerm) : G3BDNF :=
  if rcClear U hs t.neg then g3bAnd [t.lower] (g3bPos ext hs K t.pos) else []

theorem g3b_expand_eval (val : List Bool → Nat → Bool) (ext : RCExternal) (U : List RCAddress)
    (hs : List MarkerObservation) (K : Nat → G3BDNF) (t : G3BSymbolicTerm) (b : List Bool) :
    g3bEval (val b) (g3bExpand ext U hs K t) = g3Test ext (g3bActive val K) U hs b (g3bTerm val t) := by
  cases hc : rcClear U hs t.neg with
  | false => simp [g3bExpand,hc,g3bEval,g3Test,g3Term,g3bTerm,rcEligible]
  | true =>
    rw [g3bExpand,ite_eq_left hc,g3b_and_eval,g3b_eval_single,g3b_pos_eval]
    simp only [g3Test,g3Term,g3bTerm,rcEligible,hc,Bool.and_true]
    rfl

theorem g3b_expand_width (ext : RCExternal) (U : List RCAddress) (hs : List MarkerObservation)
    (K : Nat → G3BDNF) (t : G3BSymbolicTerm) (T w : Nat) (hT : 1 ≤ T)
    (hK : ∀ r, g3bWidth (K r) T) (ht : t.lower.length+t.pos.length+t.neg.length ≤ w) :
    g3bWidth (g3bExpand ext U hs K t) (w*T) := by
  cases hc : rcClear U hs t.neg with
  | false =>
    simp only [g3bExpand,hc,Bool.false_eq_true,reduceIte]
    intro u hu; cases hu
  | true =>
    simp only [g3bExpand,hc,reduceIte]
    have h1 : g3bWidth [t.lower] t.lower.length := by
      intro u hu
      have he : u = t.lower := by simpa using hu
      subst u; exact Nat.le_refl _
    have h2 := g3b_and_width _ _ _ _ h1 (g3b_pos_width ext hs K T hK t.pos)
    apply g3b_width_mono _ _ _ _ h2
    have hl : t.lower.length ≤ t.lower.length*T := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left t.lower.length hT
    calc
      _ ≤ t.lower.length*T+t.pos.length*T := Nat.add_le_add_right hl _
      _ = (t.lower.length+t.pos.length)*T := (Nat.add_mul _ _ _).symm
      _ ≤ w*T := Nat.mul_le_mul_right T (by omega)

-- A symbolic prefix DNF. Its index is clamped naturally by the list end.
def g3bPrefix (ext : RCExternal) (U : List RCAddress) (hs : List MarkerObservation) (K : Nat → G3BDNF) :
    List G3BSymbolicTerm → Nat → G3BDNF
  | [], _ => []
  | _::_, 0 => []
  | t::ts, j+1 => g3bExpand ext U hs K t ++ g3bPrefix ext U hs K ts j

theorem g3b_prefix_eval (val : List Bool → Nat → Bool) (ext : RCExternal) (U : List RCAddress)
    (hs : List MarkerObservation) (K : Nat → G3BDNF) (b : List Bool) : ∀ F j,
    g3bEval (val b) (g3bPrefix ext U hs K F j) =
      g3Prefix (g3Test ext (g3bActive val K) U hs b) (g3bFormula val F) j
  | [], _ => rfl
  | _::_, 0 => rfl
  | t::ts, j+1 => by
    change g3bEval (val b) (g3bExpand ext U hs K t ++ g3bPrefix ext U hs K ts j) =
      g3Prefix (g3Test ext (g3bActive val K) U hs b) (g3bTerm val t :: g3bFormula val ts) (j+1)
    rw [g3b_eval_append,g3b_expand_eval,g3b_prefix_eval val ext U hs K b ts j]
    cases h : g3Test ext (g3bActive val K) U hs b (g3bTerm val t) <;> simp [g3Prefix,h]

theorem g3b_prefix_width (ext : RCExternal) (U : List RCAddress) (hs : List MarkerObservation)
    (K : Nat → G3BDNF) (T w : Nat) (hT : 1 ≤ T) (hK : ∀ r, g3bWidth (K r) T) : ∀ F j,
    (∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w) →
    g3bWidth (g3bPrefix ext U hs K F j) (w*T)
  | [], _, _ => by intro t ht; cases ht
  | _::_, 0, _ => by intro t ht; cases ht
  | t::ts, j+1, hF =>
    g3b_width_append _ _ _ (g3b_expand_width ext U hs K t T w hT hK (hF t (List.Mem.head ts)))
      (g3b_prefix_width ext U hs K T w hT hK ts j (fun u hu => hF u (List.mem_cons_of_mem t hu)))

def g3bRequestDNF (ext : RCExternal) (K : Nat → G3BDNF) (F : List G3BSymbolicTerm) : G3Request → G3BDNF
  | .inl r => K r
  | .inr ((U,H),j) => g3bPrefix ext U (g3History H) K F j

def g3bFamily (C : List RCAddress) (budget : Nat) (ext : RCExternal) (K : Nat → G3BDNF) (F : List G3BSymbolicTerm) : List G3BDNF :=
  (g3Requests C budget F.length).map (g3bRequestDNF ext K F)

theorem g3b_request_eval (val : List Bool → Nat → Bool) (ext : RCExternal) (K : Nat → G3BDNF)
    (F : List G3BSymbolicTerm) (req : G3Request) (b : List Bool) :
    g3bEval (val b) (g3bRequestDNF ext K F req) = g3Predicate ext (g3bActive val K) (g3bFormula val F) req b := by
  rcases req with r | ⟨⟨U,H⟩,j⟩
  · rfl
  · exact g3b_prefix_eval val ext U (g3History H) K b F j

theorem g3b_request_width (ext : RCExternal) (K : Nat → G3BDNF) (F : List G3BSymbolicTerm)
    (T w : Nat) (hT : 1 ≤ T) (hw : 1 ≤ w) (hK : ∀ r, g3bWidth (K r) T)
    (hF : ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w) (req : G3Request) :
    g3bWidth (g3bRequestDNF ext K F req) (w*T) := by
  rcases req with r | ⟨⟨U,H⟩,j⟩
  · apply g3b_width_mono _ T _ _ (hK r)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right T hw
  · exact g3b_prefix_width ext U (g3History H) K T w hT hK F j hF

theorem g3b_family_width (C : List RCAddress) (budget : Nat) (ext : RCExternal) (K : Nat → G3BDNF)
    (F : List G3BSymbolicTerm) (T w : Nat) (hT : 1 ≤ T) (hw : 1 ≤ w)
    (hK : ∀ r, g3bWidth (K r) T) (hF : ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w) :
    ∀ P, P ∈ g3bFamily C budget ext K F → g3bWidth P (w*T) := by
  intro P hp
  change P ∈ (g3Requests C budget F.length).map (g3bRequestDNF ext K F) at hp
  obtain ⟨req,_,he⟩ := List.mem_map.mp hp
  rw [← he]
  exact g3b_request_width ext K F T w hT hw hK hF req

theorem g3b_family_length (C : List RCAddress) (budget : Nat) (ext : RCExternal) (K : Nat → G3BDNF) (F : List G3BSymbolicTerm) :
    (g3bFamily C budget ext K F).length = C.length+(2*C.length+1)^budget*(F.length+1) := by
  simp only [g3bFamily,List.length_map,g3_requests_length]

/-- The lower induction now supplies trees for actual lower DNFs rather
than for opaque Boolean predicates. The syntax is independent of val. -/
theorem g3b_lower_family_bridge (n d w s : Nat) (C : List RCAddress) (ext : RCExternal) (K : Nat → G3BDNF)
    (F : List G3BSymbolicTerm) (val : List Bool → Nat → Bool)
    (h : ∀ P, P ∈ g3bFamily C ((w+1)*s) ext K F → ∃ tree, g3TreeOK n d (fun b => g3bEval (val b) P) tree) :
    ∀ req, req ∈ g3Requests C ((w+1)*s) (g3bFormula val F).length → ∃ tree,
      g3TreeOK n d (g3Predicate ext (g3bActive val K) (g3bFormula val F) req) tree := by
  intro req hr
  have hr' : req ∈ g3Requests C ((w+1)*s) F.length := by simpa only [g3bFormula,List.length_map] using hr
  have hm : g3bRequestDNF ext K F req ∈ g3bFamily C ((w+1)*s) ext K F := List.mem_map.mpr ⟨req,hr',rfl⟩
  obtain ⟨tree,ht⟩ := h _ hm
  refine ⟨tree,ht.1,?_⟩
  intro b hb
  exact (ht.2 b hb).trans (g3b_request_eval val ext K F req b)

/-- Fully connected upper bound, conditional only on the lower symbolic
family having shallow trees. Domain and sampling realization is G4. -/
theorem g3b_symbolic_process_bound (n k d w s L : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (ds : MarkerDomains) (C : List RCAddress) (ext : RCExternal) (K : Nat → G3BDNF)
    (F : List G3BSymbolicTerm) (val : List Bool → Nat → Bool)
    (hsize : F.length ≤ 2^k)
    (hw : ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hfamily : ∀ P, P ∈ g3bFamily C ((w+1)*s) ext K F → ∃ tree, g3TreeOK n d (fun b => g3bEval (val b) P) tree)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length) :
    L^s * massSum (fun xs => tcBoolMass (4*((k+1+w)*d)-1) 1 n
      (g3ReachProcess n ds.length ext (g3bActive val K) (g3bFormula val F) xs s)) (markerWorlds ds) ≤
      (4*w)^s*(4*((k+1+w)*d))^n*markerCount ds := by
  apply g3_family_process_bound n k d w s L hd hm ds C ext (g3bActive val K) (g3bFormula val F)
  · simpa only [g3bFormula,List.length_map] using hsize
  · intro t ht
    change t ∈ F.map (g3bTerm val) at ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp ht
    subst t
    have h := hw u hu
    change u.pos.length ≤ w ∧ u.neg.length ≤ w
    constructor <;> omega
  · intro t ht p hp
    change t ∈ F.map (g3bTerm val) at ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp ht
    subst t
    exact hC u hu p hp
  · exact g3b_lower_family_bridge n d w s C ext K F val hfamily
  · exact hn
  · exact hL

#print axioms g3b_bool_eq
#print axioms g3b_eval_spec
#print axioms g3b_eval_append
#print axioms g3b_conj_append
#print axioms g3b_eval_single
#print axioms g3b_and_member
#print axioms g3b_and_eval
#print axioms g3b_and_width
#print axioms g3b_width_mono
#print axioms g3b_width_append
#print axioms g3b_pos_eval
#print axioms g3b_pos_width
#print axioms g3b_expand_eval
#print axioms g3b_expand_width
#print axioms g3b_prefix_eval
#print axioms g3b_prefix_width
#print axioms g3b_request_eval
#print axioms g3b_request_width
#print axioms g3b_family_width
#print axioms g3b_family_length
#print axioms g3b_lower_family_bridge
#print axioms g3b_symbolic_process_bound

end GlobalSingletonEncoding


/-! G4a — unrestricted truth evaluation (Event B).
Unlike rcWorld, a selected term with no actual negative blocker returns
true. The fuel-zero value is a totalization, not a correctness claim.
The absence of an s-round full trace discharges the fuel obligation.
All trees use the existing tagged memory contract. -/
namespace GlobalSingletonEncoding

def g4HitSound (xs : List Nat) (active : Nat → Bool) (hs : List MarkerObservation) : Prop :=
  ∀ p, rcHitMem p hs → tc2Actual xs active p = true

theorem g4_hit_snoc (p q : RCAddress) : ∀ hs : List MarkerObservation,
    rcHitMem p (hs++[⟨q.1,q.2,true⟩]) → rcHitMem p hs ∨ p = q
  | [], h => by
    change (q.1 = p.1 ∧ q.2 = p.2 ∧ true = true) ∨ False at h
    rcases h with he | hf
    · exact Or.inr (Prod.ext he.1.symm he.2.1.symm)
    · exact False.elim hf
  | o::os, h => by
    change (o.row = p.1 ∧ o.addr = p.2 ∧ o.hit = true) ∨
      rcHitMem p (os++[⟨q.1,q.2,true⟩]) at h
    rcases h with hh | ht
    · exact Or.inl (Or.inl hh)
    · rcases g4_hit_snoc p q os ht with hm | he
      · exact Or.inl (Or.inr hm)
      · exact Or.inr he

theorem g4_hit_sound_extend (xs : List Nat) (active : Nat → Bool)
    (hs : List MarkerObservation) (q : RCAddress) (hh : g4HitSound xs active hs)
    (hq : tc2Actual xs active q = true) :
    g4HitSound xs active (hs++[⟨q.1,q.2,true⟩]) := by
  intro p hp
  rcases g4_hit_snoc p q hs hp with hm | he
  · exact hh p hm
  · rw [he]
    exact hq

theorem g4_remembered_sound (xs : List Nat) (active : Nat → Bool)
    (U : List RCAddress) (hs : List MarkerObservation)
    (hc : markerConsistent xs hs) (hu : tc2TrueMemory xs active U)
    (hh : g4HitSound xs active hs) (p : RCAddress)
    (hm : rcRemembered U hs p = true) : tc2Actual xs active p = true := by
  rcases (rcRemembered_spec U hs xs p hc).mp hm with hp | hp
  · exact hu p hp
  · exact hh p hp

theorem g4_clear_nonblock (xs : List Nat) (active : Nat → Bool)
    (U : List RCAddress) (hs : List MarkerObservation)
    (hc : markerConsistent xs hs) (hu : tc2TrueMemory xs active U)
    (hh : g4HitSound xs active hs) : ∀ ls : List RCAddress,
    (∀ p, p ∈ ls → tc2Actual xs active p = false) → rcClear U hs ls = true
  | [], _ => rfl
  | p::ps, hn => by
    have hr : rcRemembered U hs p = false := by
      cases he : rcRemembered U hs p with
      | false => rfl
      | true =>
        have ht := g4_remembered_sound xs active U hs hc hu hh p he
        rw [hn p (List.Mem.head ps)] at ht
        cases ht
    simpa only [rcClear,hr,Bool.false_eq_true,reduceIte] using
      g4_clear_nonblock xs active U hs hc hu hh ps (fun q hq => hn q (List.mem_cons_of_mem p hq))

theorem g4_blocker_none (xs : List Nat) (active : Nat → Bool) : ∀ ls : List RCAddress,
    tc2Blocker xs active ls = none ↔ ∀ p, p ∈ ls → tc2Actual xs active p = false
  | [] => by
    constructor
    · intro _ p hp; cases hp
    · intro _; rfl
  | p::ps => by
    cases h : tc2Actual xs active p with
    | true =>
      constructor
      · intro he
        simp only [tc2Blocker,h,reduceIte] at he
        cases he
      · intro he
        have hf := he p (List.Mem.head ps)
        rw [h] at hf
        cases hf
    | false =>
      constructor
      · intro he q hq
        rcases List.mem_cons.mp hq with eq | ht
        · rw [eq]; exact h
        · exact (g4_blocker_none xs active ps).mp
            (by simpa only [tc2Blocker,h,Bool.false_eq_true,reduceIte] using he) q ht
      · intro he
        have ht := (g4_blocker_none xs active ps).mpr (fun q hq => he q (List.mem_cons_of_mem p hq))
        simpa only [tc2Blocker,h,Bool.false_eq_true,reduceIte] using ht

def g4TermValue (xs : List Nat) (active : Nat → Bool) (t : RCTerm) : Bool :=
  (t.lowerOk && t.pos.all (tc2Actual xs active)) && decide (tc2Blocker xs active t.neg = none)

def g4Truth (xs : List Nat) (active : Nat → Bool) (F : List RCTerm) : Bool :=
  F.any (g4TermValue xs active)

theorem g4_term_value_spec (xs : List Nat) (active : Nat → Bool) (t : RCTerm) :
    g4TermValue xs active t = true ↔
      t.lowerOk = true ∧ (∀ p, p ∈ t.pos → tc2Actual xs active p = true) ∧
        (∀ p, p ∈ t.neg → tc2Actual xs active p = false) := by
  unfold g4TermValue
  rw [tc2_and_spec,tc2_and_spec,tc2_all_spec]
  constructor
  · rintro ⟨⟨hl,hp⟩,hn⟩
    exact ⟨hl,hp,(g4_blocker_none xs active t.neg).mp (of_decide_eq_true hn)⟩
  · rintro ⟨hl,hp,hn⟩
    exact ⟨⟨hl,hp⟩,decide_eq_true ((g4_blocker_none xs active t.neg).mpr hn)⟩

theorem g4_truth_eligible (xs : List Nat) (active : Nat → Bool)
    (U : List RCAddress) (hs : List MarkerObservation) (t : RCTerm)
    (hc : markerConsistent xs hs) (hu : tc2TrueMemory xs active U) (hh : g4HitSound xs active hs)
    (ht : g4TermValue xs active t = true) :
    rcEligible (tc2Lookup xs) active U hs t = true := by
  obtain ⟨hl,hp,hn⟩ := (g4_term_value_spec xs active t).mp ht
  apply (tc2_eligible_spec _ _ _ _ _).mpr
  refine ⟨hl,?_,g4_clear_nonblock xs active U hs hc hu hh t.neg hn⟩
  intro p hpm
  obtain ⟨ha,hm⟩ := (tc2_actual_spec xs active p).mp (hp p hpm)
  have he := (tc2_lookup_test p.2 xs p.1).mp hm
  exact (rcPosOk_spec _ _ _ _).mpr ⟨ha,by simp only [rcVisible,he]⟩

theorem g4_eligible_terminal (xs : List Nat) (active : Nat → Bool)
    (U : List RCAddress) (hs : List MarkerObservation) (t : RCTerm)
    (hc : markerConsistent xs hs) (he : rcEligible (tc2Lookup xs) active U hs t = true)
    (hb : tc2Blocker xs active t.neg = none) : g4TermValue xs active t = true :=
  (g4_term_value_spec xs active t).mpr
    ⟨((tc2_eligible_spec _ _ _ _ _).mp he).1,
      tc2_positive_actual xs active U hs t hc he,(g4_blocker_none xs active t.neg).mp hb⟩

theorem g4_first_none (ext : RCExternal) (active : Nat → Bool)
    (U : List RCAddress) (hs : List MarkerObservation) : ∀ F : List RCTerm,
    rcFirst ext active U hs F = none → ∀ t, t ∈ F → rcEligible ext active U hs t = false
  | [], _, _, h => by cases h
  | t::ts, hf, u, hu => by
    cases he : rcEligible ext active U hs t with
    | true => simp only [rcFirst,he,reduceIte] at hf; cases hf
    | false =>
      rcases List.mem_cons.mp hu with eq | hm
      · rw [eq]; exact he
      · exact g4_first_none ext active U hs ts
          (by simpa only [rcFirst,he,Bool.false_eq_true,reduceIte] using hf) u hm

def g4Run (xs : List Nat) (active : Nat → Bool) (F : List RCTerm) :
    Nat → List RCAddress → List MarkerObservation → Bool
  | 0, _, _ => false
  | s+1, U, hs =>
    match rcFirst (tc2Lookup xs) active U hs F with
    | none => false
    | some t =>
      match tc2Blocker xs active t.neg with
      | none => true
      | some p => g4Run xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩])

/-- A terminal Boolean answer is correct when the run has fewer than s
blocking rounds. Positive and hit memories are both sound; no arbitrary
memory can be used to reject a true term. -/
theorem g4_run_correct (xs : List Nat) (active : Nat → Bool) (F : List RCTerm) :
    ∀ s U hs, markerConsistent xs hs → tc2TrueMemory xs active U → g4HitSound xs active hs →
    tc2FullTrace xs active F s U hs = none →
    g4Run xs active F s U hs = g4Truth xs active F
  | 0, _, _, _, _, _, ht => by cases ht
  | s+1, U, hs, hc, hu, hh, ht => by
    cases hf : rcFirst (tc2Lookup xs) active U hs F with
    | none =>
      have hv : g4Truth xs active F = false := by
        cases h : g4Truth xs active F with
        | false => rfl
        | true =>
          obtain ⟨t,hm,he⟩ := List.any_eq_true.mp h
          have htrue := g4_truth_eligible xs active U hs t hc hu hh he
          rw [g4_first_none (tc2Lookup xs) active U hs F hf t hm] at htrue
          cases htrue
      simp only [g4Run,hf,hv]
    | some t =>
      obtain ⟨hmem,hel⟩ := rcFirst_member _ _ _ _ F t hf
      cases hb : tc2Blocker xs active t.neg with
      | none =>
        have htrue := g4_eligible_terminal xs active U hs t hc hel hb
        have hv : g4Truth xs active F = true := List.any_eq_true.mpr ⟨t,hmem,htrue⟩
        simp only [g4Run,hf,hb,hv]
      | some p =>
        have hp := (tc2_blocker_member xs active t.neg p hb).2
        have hpos := tc2_positive_actual xs active U hs t hc hel
        have hu' : tc2TrueMemory xs active (t.pos++U) := by
          intro q hq
          rcases List.mem_append.mp hq with hl | hr
          · exact hpos q hl
          · exact hu q hr
        have hc' := rcConsistent_snoc xs ⟨p.1,p.2,true⟩ hs hc ((tc2_actual_spec xs active p).mp hp).2
        have hh' := g4_hit_sound_extend xs active hs p hh hp
        have htail : tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) = none := by
          cases he : tc2FullTrace xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) with
          | none => rfl
          | some rest => simp only [tc2FullTrace,hf,hb,he,Option.map] at ht; cases ht
        simpa only [g4Run,hf,hb] using
          g4_run_correct xs active F s (t.pos++U) (hs++[⟨p.1,p.2,true⟩]) hc' hu' hh' htail

theorem g4_empty_run_correct (xs : List Nat) (active : Nat → Bool) (F : List RCTerm)
    (s : Nat) (ht : tc2FullTrace xs active F s [] [] = none) :
    g4Run xs active F s [] [] = g4Truth xs active F :=
  g4_run_correct xs active F s [] [] True.intro
    (fun _ hp => False.elim (List.not_mem_nil hp)) (fun _ hp => False.elim hp) ht

/-! Ordered negative scan for Event B. At fixed full marker assignment,
a nonmatching address can be skipped without a base query. A matching
address queries the lower activation kernel. A hit restarts selection,
and exhaustion accepts. -/
def g4Scan (n : Nat) (xs : List Nat) (kernel : Nat → BTTree)
    (next : RCAddress → BTTree) : List RCAddress → BTTree
  | [] => .leaf true
  | p::ps =>
    if markerTest p.1 p.2 xs then g3Bind n (kernel p.1) (g4Scan n xs kernel next ps) (next p)
    else g4Scan n xs kernel next ps

theorem g4_scan_depth (n d cap : Nat) (xs : List Nat) (kernel : Nat → BTTree)
    (next : RCAddress → BTTree) : ∀ ls : List RCAddress,
    (∀ p, p ∈ ls → btDepth (kernel p.1) ≤ d) →
    (∀ p, p ∈ ls → btDepth (next p) ≤ cap) →
    btDepth (g4Scan n xs kernel next ls) ≤ ls.length*d+cap
  | [], _, _ => by simp [g4Scan,btDepth]
  | p::ps, hk, hn => by
    have ht := g4_scan_depth n d cap xs kernel next ps
      (fun q hq => hk q (List.mem_cons_of_mem p hq))
      (fun q hq => hn q (List.mem_cons_of_mem p hq))
    cases he : markerTest p.1 p.2 xs with
    | false =>
      simp only [g4Scan,he,Bool.false_eq_true,reduceIte,List.length_cons,Nat.succ_mul]
      omega
    | true =>
      have hp := hk p (List.Mem.head ps)
      have hc : btDepth (next p) ≤ ps.length*d+cap :=
        Nat.le_trans (hn p (List.Mem.head ps)) (by omega)
      have hb := g3_bind_depth n (ps.length*d+cap) _ _ ht hc (kernel p.1)
      simp only [g4Scan,he,reduceIte,List.length_cons,Nat.succ_mul]
      omega

theorem g4_scan_eval (n : Nat) (xs : List Nat) (active : Nat → Bool) (kernel : Nat → BTTree)
    (next : RCAddress → BTTree) (run : RCAddress → Bool) (b : List Bool) (hb : b.length = n) :
    ∀ ls : List RCAddress,
    (∀ p, p ∈ ls → btEval (kernel p.1) b = active p.1) →
    (∀ p, p ∈ ls → btEval (next p) b = run p) →
    btEval (g4Scan n xs kernel next ls) b =
      match tc2Blocker xs active ls with
      | none => true
      | some p => run p
  | [], _, _ => rfl
  | p::ps, hk, hn => by
    have ht := g4_scan_eval n xs active kernel next run b hb ps
      (fun q hq => hk q (List.mem_cons_of_mem p hq))
      (fun q hq => hn q (List.mem_cons_of_mem p hq))
    cases hm : markerTest p.1 p.2 xs with
    | false =>
      simpa only [g4Scan,hm,Bool.false_eq_true,reduceIte,tc2Blocker,tc2Actual,Bool.and_false] using ht
    | true =>
      simp only [g4Scan,hm,reduceIte,g3_bind_eval n b hb,hk p (List.Mem.head ps),tc2Blocker,tc2Actual,Bool.and_true]
      cases ha : active p.1 with
      | false => simpa only [ha,Bool.false_eq_true,reduceIte] using ht
      | true => simpa only [ha,reduceIte] using hn p (List.Mem.head ps)

def g4Compile (n k : Nat) (F : List G3Term)
    (pref : G3PrefixProvider) (kernel : Nat → BTTree) (xs : List Nat) :
    Nat → List RCAddress → List MarkerObservation → BTTree
  | 0, _, _ => .leaf false
  | s+1, U, hs => g3Select n k F.length (pref U hs) (fun j =>
    match g3At F j with
    | none => .leaf false
    | some t => g4Scan n xs kernel
        (fun p => g4Compile n k F pref kernel xs s (t.pos++U) (hs++[⟨p.1,p.2,true⟩])) t.neg)

theorem g4_compile_depth (n k d w K : Nat) (C : List RCAddress) (F : List G3Term)
    (pref : G3PrefixProvider) (kernel : Nat → BTTree) (xs : List Nat)
    (hw : ∀ t, t ∈ F → t.pos.length ≤ w ∧ t.neg.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hp : ∀ U hs, g3KeyOK C U hs → U.length+hs.length ≤ K → ∀ j, j ≤ F.length → btDepth (pref U hs j) ≤ d)
    (hk : ∀ p : RCAddress, p ∈ C → btDepth (kernel p.1) ≤ d) : ∀ s U hs,
    g3KeyOK C U hs → U.length+hs.length+(w+1)*s ≤ K →
    btDepth (g4Compile n k F pref kernel xs s U hs) ≤ s*((k+1+w)*d)
  | 0, _, _, _, _ => by simp [g4Compile,btDepth]
  | s+1, U, hs, hh, hbudget => by
    have hcont : ∀ j, btDepth (match g3At F j with
      | none => .leaf false
      | some t => g4Scan n xs kernel
          (fun p => g4Compile n k F pref kernel xs s (t.pos++U) (hs++[⟨p.1,p.2,true⟩])) t.neg)
        ≤ w*d+s*((k+1+w)*d) := by
      intro j
      cases ht : g3At F j with
      | none => exact Nat.zero_le _
      | some t =>
        have hm := g3_at_member F j t ht
        have hwidth := hw t hm
        have hnext : ∀ p : RCAddress, p ∈ t.neg → btDepth (g4Compile n k F pref kernel xs s
          (t.pos++U) (hs++[⟨p.1,p.2,true⟩])) ≤ s*((k+1+w)*d) := by
          intro p hpm
          apply g4_compile_depth n k d w K C F pref kernel xs hw hC hp hk s _ _
            (g3_key_extend C U t.pos hs p hh (fun q hq => hC t hm q (Or.inl hq)) (hC t hm p (Or.inr hpm)))
          simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
          rw [Nat.mul_succ] at hbudget
          omega
        have hscan := g4_scan_depth n d (s*((k+1+w)*d)) xs kernel _ t.neg
          (fun p hpm => hk p (hC t hm p (Or.inr hpm))) hnext
        exact Nat.le_trans hscan (Nat.add_le_add_right (Nat.mul_le_mul_right d hwidth.2) _)
    have hsel := g3_select_depth n k F.length d (w*d+s*((k+1+w)*d)) (pref U hs) _
      (hp U hs hh (by omega)) hcont
    change btDepth (g3Select n k F.length (pref U hs) (fun j =>
      match g3At F j with
      | none => .leaf false
      | some t => g4Scan n xs kernel
          (fun p => g4Compile n k F pref kernel xs s (t.pos++U) (hs++[⟨p.1,p.2,true⟩])) t.neg)) ≤ _
    apply Nat.le_trans hsel
    rw [Nat.succ_mul s ((k+1+w)*d)]
    have he : (k+1+w)*d = (k+1)*d+w*d := Nat.add_mul (k+1) w d
    omega

theorem g4_compile_eval (n k w K : Nat) (C : List RCAddress) (b : List Bool) (hb : b.length = n)
    (active : List Bool → Nat → Bool) (F : List G3Term)
    (pref : G3PrefixProvider) (kernel : Nat → BTTree) (xs : List Nat)
    (hsize : F.length ≤ 2^k) (hw : ∀ t, t ∈ F → t.pos.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hp : ∀ U hs, g3KeyOK C U hs → U.length+hs.length ≤ K → ∀ j, j ≤ F.length →
      btEval (pref U hs j) b = g3Prefix (g3Test (tc2Lookup xs) active U hs b) F j)
    (hk : ∀ p : RCAddress, p ∈ C → btEval (kernel p.1) b = active b p.1) : ∀ s U hs,
    g3KeyOK C U hs → U.length+hs.length+(w+1)*s ≤ K →
    btEval (g4Compile n k F pref kernel xs s U hs) b =
      g4Run xs (active b) (g3Formula F b) s U hs
  | 0, _, _, _, _ => rfl
  | s+1, U, hs, hh, hbudget => by
    let P := g3Test (tc2Lookup xs) active U hs b
    let rank := g3Rank P F
    let cont : Nat → BTTree := fun j => match g3At F j with
      | none => .leaf false
      | some t => g4Scan n xs kernel
          (fun p => g4Compile n k F pref kernel xs s (t.pos++U) (hs++[⟨p.1,p.2,true⟩])) t.neg
    have hsel := g3_select_eval n k b hb F P (pref U hs) cont hsize (hp U hs hh (by omega))
    have hfirst := g3_first_rank (tc2Lookup xs) active U hs b F
    change rcFirst (tc2Lookup xs) (active b) U hs (g3Formula F b) = (g3At F rank).map (g3Term b) at hfirst
    change btEval (g3Select n k F.length (pref U hs) cont) b = _
    rw [hsel]
    change (if rank < F.length then btEval (cont rank) b else false) = _
    by_cases hlt : rank < F.length
    · rw [ite_eq_left hlt]
      cases ht : g3At F rank with
      | none => simp only [cont,ht,btEval,g4Run,hfirst,Option.map]
      | some t =>
        have hm := g3_at_member F rank t ht
        let next := fun p : RCAddress => g4Compile n k F pref kernel xs s
          (t.pos++U) (hs++[⟨p.1,p.2,true⟩])
        let run := fun p : RCAddress => g4Run xs (active b) (g3Formula F b) s
          (t.pos++U) (hs++[⟨p.1,p.2,true⟩])
        have hnext : ∀ p : RCAddress, p ∈ t.neg → btEval (next p) b = run p := by
          intro p hpm
          apply g4_compile_eval n k w K C b hb active F pref kernel xs hsize hw hC hp hk s _ _
            (g3_key_extend C U t.pos hs p hh (fun q hq => hC t hm q (Or.inl hq)) (hC t hm p (Or.inr hpm)))
          simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
          rw [Nat.mul_succ] at hbudget
          have hwidth := hw t hm
          omega
        have hscan := g4_scan_eval n xs (active b) kernel next run b hb t.neg
          (fun p hpm => hk p (hC t hm p (Or.inr hpm))) hnext
        simpa only [cont,ht,g4Run,hfirst,Option.map,g3Term,next,run] using hscan
    · have he : rank = F.length := by have hle := g3_rank_le P F; omega
      have ht : g3At F rank = none := by rw [he]; exact g3_at_end F
      simp only [ite_eq_right hlt,g4Run,hfirst,ht,Option.map]

/-- Conditional on the no-s-blocking-round event, the *unrestricted*
compiler computes formula truth. No truth is asserted at exhausted fuel. -/
theorem g4_provider_truth_tree (n k d w s : Nat) (C : List RCAddress)
    (active : List Bool → Nat → Bool) (F : List G3Term)
    (pref : G3PrefixProvider) (kernel : Nat → BTTree) (xs : List Nat)
    (hp : g3ProviderOK n k d w s C (tc2Lookup xs) active F pref kernel) :
    ∃ T : BTTree, btDepth T ≤ s*((k+1+w)*d) ∧
      ∀ b, b.length = n →
        tc2FullTrace xs (active b) (g3Formula F b) s [] [] = none →
        btEval T b = g4Truth xs (active b) (g3Formula F b) := by
  obtain ⟨hsize,hw,hC,hpref,hkernel⟩ := hp
  have hh : g3KeyOK C [] [] := ⟨fun _ h => False.elim (List.not_mem_nil h),fun _ h => False.elim (List.not_mem_nil h)⟩
  have hb : ([] : List RCAddress).length+([] : List MarkerObservation).length+(w+1)*s ≤ (w+1)*s := by simp
  refine ⟨g4Compile n k F pref kernel xs s [] [],
    g4_compile_depth n k d w ((w+1)*s) C F pref kernel xs hw hC
      (fun U hs hh hb j hj => (hpref U hs hh hb j hj).1) (fun p h => (hkernel p h).1) s [] [] hh hb,?_⟩
  intro b hlen htrace
  have he := g4_compile_eval n k w ((w+1)*s) C b hlen active F pref kernel xs hsize
    (fun t ht => (hw t ht).1) hC (fun U hs hh hb j hj => (hpref U hs hh hb j hj).2 b hlen)
    (fun p h => (hkernel p h).2 b hlen) s [] [] hh hb
  exact he.trans (g4_empty_run_correct xs (active b) (g3Formula F b) s htrace)

theorem g4_symbolic_truth_tree (n k d w s : Nat) (C : List RCAddress) (xs : List Nat)
    (K : Nat → G3BDNF) (F : List G3BSymbolicTerm) (val : List Bool → Nat → Bool)
    (hsize : F.length ≤ 2^k)
    (hw : ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hfamily : ∀ P, P ∈ g3bFamily C ((w+1)*s) (tc2Lookup xs) K F → ∃ tree,
      g3TreeOK n d (fun b => g3bEval (val b) P) tree) :
    ∃ T : BTTree, btDepth T ≤ s*((k+1+w)*d) ∧
      ∀ b, b.length = n →
        tc2FullTrace xs (g3bActive val K b) (g3Formula (g3bFormula val F) b) s [] [] = none →
        btEval T b = g4Truth xs (g3bActive val K b) (g3Formula (g3bFormula val F) b) := by
  have hsize' : (g3bFormula val F).length ≤ 2^k := by simpa only [g3bFormula,List.length_map] using hsize
  have hw' : ∀ t, t ∈ g3bFormula val F → t.pos.length ≤ w ∧ t.neg.length ≤ w := by
    intro t ht
    change t ∈ F.map (g3bTerm val) at ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp ht
    subst t
    have h := hw u hu
    change u.pos.length ≤ w ∧ u.neg.length ≤ w
    constructor <;> omega
  have hC' : ∀ t, t ∈ g3bFormula val F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C := by
    intro t ht p hp
    change t ∈ F.map (g3bTerm val) at ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp ht
    subst t
    exact hC u hu p hp
  obtain ⟨tab,htab⟩ := g3_provider_from_family n k d w s C (tc2Lookup xs)
    (g3bActive val K) (g3bFormula val F) hsize' hw' hC'
    (g3b_lower_family_bridge n d w s C (tc2Lookup xs) K F val hfamily)
  exact g4_provider_truth_tree n k d w s C (g3bActive val K) (g3bFormula val F)
    (g3TablePrefix tab) (g3TableKernel tab) xs htab


/-! Reindex the residual cube after 0-only thinning. This is a change of
representation, not a new random restriction. A formerly invalid read
still rejects (it is not a query of a fixed-zero bit). -/
def g4FreeCount : List Bool → Nat
  | [] => 0
  | false::ms => g4FreeCount ms
  | true::ms => g4FreeCount ms+1

def g4Embed : List Bool → List Bool → List Bool
  | [], _ => []
  | false::ms, bs => false::g4Embed ms bs
  | true::ms, [] => false::g4Embed ms []
  | true::ms, b::bs => b::g4Embed ms bs

inductive G4Slot where
  | invalid
  | fixed
  | free (coord : Nat)

def g4Shift : G4Slot → G4Slot
  | .invalid => .invalid
  | .fixed => .fixed
  | .free i => .free (i+1)

def g4Slot : List Bool → Nat → G4Slot
  | [], _ => .invalid
  | false::_, 0 => .fixed
  | true::_, 0 => .free 0
  | false::ms, i+1 => g4Slot ms i
  | true::ms, i+1 => g4Shift (g4Slot ms i)

theorem g4_embed_length : ∀ mask b,
    (g4Embed mask b).length = mask.length
  | [], _ => rfl
  | false::ms, bs => by
    simp only [g4Embed,List.length_cons,g4_embed_length ms bs]
  | true::ms, [] => by
    simp only [g4Embed,List.length_cons,g4_embed_length ms []]
  | true::ms, b::bs => by
    simp only [g4Embed,List.length_cons,g4_embed_length ms bs]

theorem g4_embed_fits : ∀ mask b, b.length = g4FreeCount mask →
    tcCubeFits mask (g4Embed mask b)
  | [], _, _ => True.intro
  | false::ms, bs, h => by
    refine ⟨?_,g4_embed_fits ms bs h⟩
    intro hf; cases hf
  | true::ms, [], h => by
    exact False.elim (Nat.noConfusion h)
  | true::ms, b::bs, h => by
    have ht : bs.length = g4FreeCount ms := by
      simp only [List.length_cons,g4FreeCount] at h
      omega
    exact ⟨fun _ => rfl,g4_embed_fits ms bs ht⟩

/-- Every member of the old 0-only cube is represented in the new free
coordinates. This direction prevents weakening a universal truth claim
by silently dropping some surviving worlds. -/
theorem g4_embed_surjective : ∀ mask b, tcCubeFits mask b →
    ∃ short, short.length = g4FreeCount mask ∧ g4Embed mask short = b
  | [], [], _ => ⟨[],rfl,rfl⟩
  | [], _::_, h => False.elim h
  | _::_, [], h => False.elim h
  | false::ms, b::bs, h => by
    have hb : b = false := by
      cases b with
      | false => rfl
      | true => cases h.1 rfl
    subst b
    obtain ⟨short,hl,he⟩ := g4_embed_surjective ms bs h.2
    exact ⟨short,hl,by simp only [g4Embed,he]⟩
  | true::ms, b::bs, h => by
    obtain ⟨short,hl,he⟩ := g4_embed_surjective ms bs h.2
    exact ⟨b::short,by simp only [List.length_cons,g4FreeCount,hl],
      by simp only [g4Embed,he]⟩

theorem g4_read_embedding : ∀ mask b i, b.length = g4FreeCount mask →
    btRead i (g4Embed mask b) =
      match g4Slot mask i with
      | .invalid => none
      | .fixed => some false
      | .free j => btRead j b
  | [], bs, i, _ => by cases i <;> rfl
  | false::ms, bs, 0, _ => rfl
  | false::ms, bs, i+1, h => g4_read_embedding ms bs i h
  | true::ms, [], i, h => by
    simp only [List.length_nil,g4FreeCount] at h
    omega
  | true::ms, b::bs, 0, _ => rfl
  | true::ms, b::bs, i+1, h => by
    have ht : bs.length = g4FreeCount ms := by
      simp only [List.length_cons,g4FreeCount] at h
      omega
    have he := g4_read_embedding ms bs i ht
    change btRead i (g4Embed ms bs) =
      (match g4Shift (g4Slot ms i) with
      | .invalid => none
      | .fixed => some false
      | .free j => btRead j (b::bs))
    rw [he]
    cases g4Slot ms i <;> rfl

def g4RestrictTree (mask : List Bool) : BTTree → BTTree
  | .leaf b => .leaf b
  | .query i lo hi =>
    match g4Slot mask i with
    | .invalid => .leaf false
    | .fixed => g4RestrictTree mask lo
    | .free j => .query j (g4RestrictTree mask lo) (g4RestrictTree mask hi)

theorem g4_restrict_depth (mask : List Bool) : ∀ T,
    btDepth (g4RestrictTree mask T) ≤ btDepth T
  | .leaf _ => Nat.le_refl _
  | .query i lo hi => by
    have hl := g4_restrict_depth mask lo
    have hh := g4_restrict_depth mask hi
    have h1 := Nat.le_max_left (btDepth lo) (btDepth hi)
    have h2 := Nat.le_max_right (btDepth lo) (btDepth hi)
    cases hs : g4Slot mask i with
    | invalid => simp [g4RestrictTree,hs,btDepth]
    | fixed =>
      simp only [g4RestrictTree,hs,btDepth]
      omega
    | free j =>
      have hm : max (btDepth (g4RestrictTree mask lo)) (btDepth (g4RestrictTree mask hi)) ≤
          max (btDepth lo) (btDepth hi) := by
        by_cases he : btDepth (g4RestrictTree mask lo) ≤ btDepth (g4RestrictTree mask hi)
        · rw [Nat.max_eq_right he]; omega
        · have he' : btDepth (g4RestrictTree mask hi) ≤ btDepth (g4RestrictTree mask lo) := by omega
          rw [Nat.max_eq_left he']; omega
      simp only [g4RestrictTree,hs,btDepth]
      omega

theorem g4_restrict_eval (mask b : List Bool) (hb : b.length = g4FreeCount mask) : ∀ T,
    btEval (g4RestrictTree mask T) b = btEval T (g4Embed mask b)
  | .leaf _ => rfl
  | .query i lo hi => by
    have hr := g4_read_embedding mask b i hb
    cases hs : g4Slot mask i with
    | invalid =>
      have he : btRead i (g4Embed mask b) = none := by simpa only [hs] using hr
      simp only [g4RestrictTree,hs,btEval,he]
    | fixed =>
      have he : btRead i (g4Embed mask b) = some false := by simpa only [hs] using hr
      simpa only [g4RestrictTree,hs,btEval,he] using g4_restrict_eval mask b hb lo
    | free j =>
      have he : btRead i (g4Embed mask b) = btRead j b := by simpa only [hs] using hr
      simp only [g4RestrictTree,hs,btEval,he]
      cases hv : btRead j b with
      | none => rfl
      | some v =>
        cases v with
        | false => exact g4_restrict_eval mask b hb lo
        | true => exact g4_restrict_eval mask b hb hi

/-- Event B on the actual residual free coordinates, rather than a truth
claim on arbitrary full inputs. The no-bad-round condition is quantified
over the entire surviving cube. -/
theorem g4_residual_truth_tree (n k d w s : Nat) (C : List RCAddress) (xs : List Nat)
    (K : Nat → G3BDNF) (F : List G3BSymbolicTerm) (val : List Bool → Nat → Bool)
    (mask : List Bool) (hm : mask.length = n)
    (hsize : F.length ≤ 2^k)
    (hw : ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hfamily : ∀ P, P ∈ g3bFamily C ((w+1)*s) (tc2Lookup xs) K F → ∃ tree,
      g3TreeOK n d (fun b => g3bEval (val b) P) tree)
    (hgood : ∀ b, tcCubeFits mask b →
      tc2FullTrace xs (g3bActive val K b) (g3Formula (g3bFormula val F) b) s [] [] = none) :
    ∃ T, g3TreeOK (g4FreeCount mask) (s*((k+1+w)*d))
      (fun b => g4Truth xs (g3bActive val K (g4Embed mask b))
        (g3Formula (g3bFormula val F) (g4Embed mask b))) T := by
  obtain ⟨T,hdepth,hsem⟩ := g4_symbolic_truth_tree n k d w s C xs K F val hsize hw hC hfamily
  refine ⟨g4RestrictTree mask T,Nat.le_trans (g4_restrict_depth mask T) hdepth,?_⟩
  intro b hb
  exact (g4_restrict_eval mask b hb T).trans
    (hsem (g4Embed mask b) ((g4_embed_length mask b).trans hm)
      (hgood (g4Embed mask b) (g4_embed_fits mask b hb)))

/-! A real lower family for a finite batch of upper formulas. For clarity
we concatenate the entire per-formula families, including repeated kernel
requests. This gives HB, not B, for the kernel term. No deduplication
claim is needed to apply the lower induction. -/
def g4LowerBatch (C : List RCAddress) (budget : Nat) (ext : RCExternal) (K : Nat → G3BDNF) :
    List (List G3BSymbolicTerm) → List G3BDNF
  | [] => []
  | F::Fs => g3bFamily C budget ext K F ++ g4LowerBatch C budget ext K Fs

theorem g4_batch_member (C : List RCAddress) (budget : Nat) (ext : RCExternal) (K : Nat → G3BDNF) :
    ∀ Fs P, P ∈ g4LowerBatch C budget ext K Fs ↔
      ∃ F, F ∈ Fs ∧ P ∈ g3bFamily C budget ext K F
  | [], P => by
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | F::Fs, P => by
    change P ∈ g3bFamily C budget ext K F ++ g4LowerBatch C budget ext K Fs ↔ _
    rw [List.mem_append,g4_batch_member C budget ext K Fs P]
    constructor
    · rintro (h | ⟨G,hG,hP⟩)
      · exact ⟨F,List.Mem.head Fs,h⟩
      · exact ⟨G,List.mem_cons_of_mem F hG,hP⟩
    · rintro ⟨G,hG,hP⟩
      rcases List.mem_cons.mp hG with he | ht
      · subst G; exact Or.inl hP
      · exact Or.inr ⟨G,ht,hP⟩

def g4LowerBudget (B M w s H : Nat) : Nat :=
  H*(B+(2*B+1)^((w+1)*s)*(M+1))

theorem g4_batch_length (C : List RCAddress) (budget : Nat) (ext : RCExternal)
    (K : Nat → G3BDNF) (B M : Nat) (hB : C.length ≤ B) :
    ∀ Fs, (∀ F, F ∈ Fs → F.length ≤ M) →
    (g4LowerBatch C budget ext K Fs).length ≤ Fs.length*(B+(2*B+1)^budget*(M+1))
  | [], _ => by simp [g4LowerBatch]
  | F::Fs, h => by
    have ht := g4_batch_length C budget ext K B M hB Fs (fun G hG => h G (List.mem_cons_of_mem F hG))
    have hp : (2*C.length+1)^budget ≤ (2*B+1)^budget := tc_pow_mono _ _ (by omega) _
    have hm : F.length+1 ≤ M+1 := Nat.add_le_add_right (h F (List.Mem.head Fs)) 1
    have hf : C.length+(2*C.length+1)^budget*(F.length+1) ≤ B+(2*B+1)^budget*(M+1) :=
      Nat.add_le_add hB (Nat.mul_le_mul hp hm)
    simp only [g4LowerBatch,List.length_append,g3b_family_length,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm (Fs.length * _)]
    exact Nat.add_le_add hf ht

theorem g4_batch_budget (C : List RCAddress) (ext : RCExternal) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (B M w s H : Nat)
    (hB : C.length ≤ B) (hH : Fs.length ≤ H) (hM : ∀ F, F ∈ Fs → F.length ≤ M) :
    (g4LowerBatch C ((w+1)*s) ext K Fs).length ≤ g4LowerBudget B M w s H :=
  Nat.le_trans (g4_batch_length C ((w+1)*s) ext K B M hB Fs hM)
    (Nat.mul_le_mul_right _ hH)

theorem g4_batch_width (C : List RCAddress) (budget : Nat) (ext : RCExternal) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (T w : Nat) (hT : 1 ≤ T) (hw : 1 ≤ w)
    (hK : ∀ r, g3bWidth (K r) T)
    (hF : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w) :
    ∀ P, P ∈ g4LowerBatch C budget ext K Fs → g3bWidth P (w*T) := by
  intro P hp
  obtain ⟨F,hFm,hPm⟩ := (g4_batch_member C budget ext K Fs P).mp hp
  exact g3b_family_width C budget ext K F T w hT hw hK (hF F hFm) P hPm

/-- A single lower-batch success certificate is sufficient for all
unrestricted formulas on the same surviving cube. The lower-batch
certificate must still be produced by the tower induction. -/
theorem g4_batch_residual_truth (n k d w s : Nat) (C : List RCAddress) (xs : List Nat)
    (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (val : List Bool → Nat → Bool)
    (mask : List Bool) (hm : mask.length = n)
    (hsize : ∀ F, F ∈ Fs → F.length ≤ 2^k)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hbatch : ∀ P, P ∈ g4LowerBatch C ((w+1)*s) (tc2Lookup xs) K Fs → ∃ tree,
      g3TreeOK n d (fun b => g3bEval (val b) P) tree)
    (hgood : ∀ F, F ∈ Fs → ∀ b, tcCubeFits mask b →
      tc2FullTrace xs (g3bActive val K b) (g3Formula (g3bFormula val F) b) s [] [] = none) :
    ∀ F, F ∈ Fs → ∃ T, g3TreeOK (g4FreeCount mask) (s*((k+1+w)*d))
      (fun b => g4Truth xs (g3bActive val K (g4Embed mask b))
        (g3Formula (g3bFormula val F) (g4Embed mask b))) T := by
  intro F hF
  exact g4_residual_truth_tree n k d w s C xs K F val mask hm (hsize F hF) (hw F hF) (hC F hF)
    (fun P hp => hbatch P ((g4_batch_member C ((w+1)*s) (tc2Lookup xs) K Fs P).mpr ⟨F,hF,hp⟩))
    (hgood F hF)


/-! Event A: the concrete list supplied to the verified capture theorem
is now generated from a common finite base cube and formula batch.
The upper event is *the same Boolean event*, before any conditional
marker-law change of variables. The latter remains the G4b obligation. -/
def g4CubeInputs (mask : List Bool) : List (List Bool) :=
  keepItems (g3Fits mask) (finiteWords [false,true] mask.length)

theorem g4_cube_inputs (mask b : List Bool) :
    b ∈ g4CubeInputs mask ↔ tcCubeFits mask b := by
  unfold g4CubeInputs
  rw [keepItems_mem,g3_fits_spec]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨(finiteWords_mem [false,true] mask.length b).mpr
      ⟨bt_cube_length mask b h,?_⟩,h⟩
    intro x _
    cases x <;> simp

def g4World (xs : List Nat) (K : Nat → G3BDNF) (val : List Bool → Nat → Bool)
    (F : List G3BSymbolicTerm) (b : List Bool) : TC2BWorld :=
  ⟨xs,g3bActive val K b,g3Formula (g3bFormula val F) b⟩

def g4CubeWorlds (mask : List Bool) (xs : List Nat) (K : Nat → G3BDNF)
    (val : List Bool → Nat → Bool) : List (List G3BSymbolicTerm) → List TC2BWorld
  | [] => []
  | F::Fs => (g4CubeInputs mask).map (g4World xs K val F) ++ g4CubeWorlds mask xs K val Fs

theorem g4_cube_worlds_member (mask : List Bool) (xs : List Nat) (K : Nat → G3BDNF)
    (val : List Bool → Nat → Bool) : ∀ Fs x,
    x ∈ g4CubeWorlds mask xs K val Fs ↔
      ∃ F, F ∈ Fs ∧ ∃ b, tcCubeFits mask b ∧ g4World xs K val F b = x
  | [], x => by
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | F::Fs, x => by
    change x ∈ (g4CubeInputs mask).map (g4World xs K val F) ++ g4CubeWorlds mask xs K val Fs ↔ _
    rw [List.mem_append,g4_cube_worlds_member mask xs K val Fs x]
    constructor
    · rintro (h | ⟨G,hG,b,hb,he⟩)
      · obtain ⟨b,hb,he⟩ := List.mem_map.mp h
        exact ⟨F,List.Mem.head Fs,b,(g4_cube_inputs mask b).mp hb,he⟩
      · exact ⟨G,List.mem_cons_of_mem F hG,b,hb,he⟩
    · rintro ⟨G,hG,b,hb,he⟩
      rcases List.mem_cons.mp hG with hg | ht
      · subst G
        exact Or.inl (List.mem_map.mpr ⟨b,(g4_cube_inputs mask b).mpr hb,he⟩)
      · exact Or.inr ⟨G,ht,b,hb,he⟩

structure G4LayerOutcome where
  markers : List Nat
  mask : List Bool
  val : List Bool → Nat → Bool

def g4BadA (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat)
    (o : G4LayerOutcome) : Bool :=
  ParallelCycleControls.finiteBad s (g4CubeWorlds o.mask o.markers K o.val Fs)

def g4RestrictedA (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat)
    (o : G4LayerOutcome) (hide : List Bool) : Bool :=
  Fs.any (fun F => g3ReachProcess o.mask.length o.markers.length
    (tc2Split o.markers (tc2bMask hide)) (g3bActive o.val K)
    (g3bFormula o.val F) o.markers s o.mask)

theorem g4_no_bad_A (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat)
    (o : G4LayerOutcome) (h : g4BadA K Fs s o = false) :
    ∀ F, F ∈ Fs → ∀ b, tcCubeFits o.mask b →
      tc2FullTrace o.markers (g3bActive o.val K b) (g3Formula (g3bFormula o.val F) b) s [] [] = none := by
  intro F hF b hb
  let x := g4World o.markers K o.val F b
  have hx : x ∈ g4CubeWorlds o.mask o.markers K o.val Fs :=
    (g4_cube_worlds_member o.mask o.markers K o.val Fs x).mpr ⟨F,hF,b,hb,rfl⟩
  cases ht : tc2FullTrace o.markers (g3bActive o.val K b) (g3Formula (g3bFormula o.val F) b) s [] [] with
  | none => rfl
  | some tr =>
    have hbad : tc2bBad s x = true := by
      have he : tc2bFull s x = some tr := ht
      simp only [tc2bBad,he]
    have he : g4BadA K Fs s o = true := List.any_eq_true.mpr ⟨x,hx,hbad⟩
    rw [h] at he
    cases he

/-- Pointwise identification of the two Event-A sides. In particular
neither side counts reachable leaves with multiplicity. -/
theorem g4_restricted_A_identity (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat)
    (o : G4LayerOutcome) (hide : List Bool) :
    ParallelCycleControls.finiteRestricted s (g4CubeWorlds o.mask o.markers K o.val Fs) hide =
      g4RestrictedA K Fs s o hide := by
  apply g3b_bool_eq
  unfold ParallelCycleControls.finiteRestricted g4RestrictedA
  rw [List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨x,hx,hcap⟩
    obtain ⟨F,hF,b,hb,he⟩ := (g4_cube_worlds_member o.mask o.markers K o.val Fs x).mp hx
    subst x
    refine ⟨F,hF,?_⟩
    apply (g3_process_reach_spec o.mask.length o.markers.length
      (tc2Split o.markers (tc2bMask hide)) (g3bActive o.val K)
      (g3bFormula o.val F) o.markers s o.mask rfl).mpr
    exact ⟨b,hb,hcap⟩
  · rintro ⟨F,hF,hreach⟩
    obtain ⟨b,hb,hcap⟩ := (g3_process_reach_spec o.mask.length o.markers.length
      (tc2Split o.markers (tc2bMask hide)) (g3bActive o.val K)
      (g3bFormula o.val F) o.markers s o.mask rfl).mp hreach
    let x := g4World o.markers K o.val F b
    exact ⟨x,(g4_cube_worlds_member o.mask o.markers K o.val Fs x).mpr ⟨F,hF,b,hb,rfl⟩,hcap⟩

theorem g4_world_term_member (xs : List Nat) (K : Nat → G3BDNF) (val : List Bool → Nat → Bool)
    (F : List G3BSymbolicTerm) (b : List Bool) (t : RCTerm)
    (ht : t ∈ (g4World xs K val F b).formula) :
    ∃ u, u ∈ F ∧ g3Term b (g3bTerm val u) = t := by
  change t ∈ (F.map (g3bTerm val)).map (g3Term b) at ht
  obtain ⟨v,hv,he⟩ := List.mem_map.mp ht
  obtain ⟨u,hu,he'⟩ := List.mem_map.mp hv
  exact ⟨u,hu,(congrArg (g3Term b) he').trans he⟩

/-- The concrete capture lift uses the actual list of surviving inputs
and upper formulas. Its output event is exactly the union of the
g3ReachProcess events to which G3b's bound applies. No witness-list or
event-identification assumption is left. The product law for outcomes
and conditioning on exterior addresses are not yet assumed proved. -/
theorem g4_concrete_capture_lift (outcomes : List G4LayerOutcome) (W : G4LayerOutcome → Nat)
    (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (w s R : Nat)
    (hl : ∀ o, o ∈ outcomes → o.markers.length = R)
    (hn : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos → ∀ q, q ∈ t.neg → p.1 ≠ q.1)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w) :
    (w^(w*s)*(w+1)^R) * massSum (fun o => if g4BadA K Fs s o then W o else 0) outcomes ≤
      (w+1)^((w+1)*s) * massSum (fun o => W o*tcBoolMass w 1 R (g4RestrictedA K Fs s o)) outcomes := by
  let worlds := fun o : G4LayerOutcome => g4CubeWorlds o.mask o.markers K o.val Fs
  have hlen : ∀ o, o ∈ outcomes → ∀ x, x ∈ worlds o → x.markers.length = R := by
    intro o ho x hx
    obtain ⟨F,_,b,_,he⟩ := (g4_cube_worlds_member o.mask o.markers K o.val Fs x).mp hx
    subst x
    exact hl o ho
  have hnorm : ∀ o, o ∈ outcomes → ∀ x, x ∈ worlds o → tc2Normalized x.formula := by
    intro o _ x hx
    obtain ⟨F,hF,b,_,he⟩ := (g4_cube_worlds_member o.mask o.markers K o.val Fs x).mp hx
    subst x
    intro t ht p hp q hq
    obtain ⟨u,hu,hut⟩ := g4_world_term_member o.markers K o.val F b t ht
    subst t
    exact hn F hF u hu p hp q hq
  have hwidth : ∀ o, o ∈ outcomes → ∀ x, x ∈ worlds o → ∀ t, t ∈ x.formula → t.pos.length ≤ w := by
    intro o _ x hx t ht
    obtain ⟨F,hF,b,_,he⟩ := (g4_cube_worlds_member o.mask o.markers K o.val Fs x).mp hx
    subst x
    obtain ⟨u,hu,hut⟩ := g4_world_term_member o.markers K o.val F b t ht
    subst t
    have hh := hw F hF u hu
    change u.pos.length ≤ w
    omega
  have h := ParallelCycleControls.finite_bad_cube_lift outcomes W worlds w s R hlen hnorm hwidth
  have he : massSum (fun o => W o*tcBoolMass w 1 R (ParallelCycleControls.finiteRestricted s (worlds o))) outcomes =
      massSum (fun o => W o*tcBoolMass w 1 R (g4RestrictedA K Fs s o)) outcomes := by
    apply massSum_congr
    intro o _
    have hf : ParallelCycleControls.finiteRestricted s (worlds o) = g4RestrictedA K Fs s o :=
      funext (g4_restricted_A_identity K Fs s o)
    rw [hf]
  rw [he] at h
  exact h

/-- One common Event-A failure flag and one batch success certificate
now imply correct Event-B trees on every surviving free input. -/
theorem g4_good_outcome_truth (k d w s : Nat) (C : List RCAddress) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (o : G4LayerOutcome)
    (hsize : ∀ F, F ∈ Fs → F.length ≤ 2^k)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hbatch : ∀ P, P ∈ g4LowerBatch C ((w+1)*s) (tc2Lookup o.markers) K Fs → ∃ tree,
      g3TreeOK o.mask.length d (fun b => g3bEval (o.val b) P) tree)
    (hgood : g4BadA K Fs s o = false) :
    ∀ F, F ∈ Fs → ∃ T, g3TreeOK (g4FreeCount o.mask) (s*((k+1+w)*d))
      (fun b => g4Truth o.markers (g3bActive o.val K (g4Embed o.mask b))
        (g3Formula (g3bFormula o.val F) (g4Embed o.mask b))) T :=
  g4_batch_residual_truth o.mask.length k d w s C o.markers K Fs o.val o.mask rfl hsize hw hC hbatch
    (g4_no_bad_A K Fs s o hgood)


#print axioms g4_hit_snoc
#print axioms g4_hit_sound_extend
#print axioms g4_remembered_sound
#print axioms g4_clear_nonblock
#print axioms g4_blocker_none
#print axioms g4_term_value_spec
#print axioms g4_truth_eligible
#print axioms g4_eligible_terminal
#print axioms g4_first_none
#print axioms g4_run_correct
#print axioms g4_empty_run_correct
#print axioms g4_scan_depth
#print axioms g4_scan_eval
#print axioms g4_compile_depth
#print axioms g4_compile_eval
#print axioms g4_provider_truth_tree
#print axioms g4_symbolic_truth_tree
#print axioms g4_embed_length
#print axioms g4_embed_fits
#print axioms g4_embed_surjective
#print axioms g4_read_embedding
#print axioms g4_restrict_depth
#print axioms g4_restrict_eval
#print axioms g4_residual_truth_tree
#print axioms g4_batch_member
#print axioms g4_batch_length
#print axioms g4_batch_budget
#print axioms g4_batch_width
#print axioms g4_batch_residual_truth
#print axioms g4_cube_inputs
#print axioms g4_cube_worlds_member
#print axioms g4_no_bad_A
#print axioms g4_restricted_A_identity
#print axioms g4_world_term_member
#print axioms g4_concrete_capture_lift
#print axioms g4_good_outcome_truth

end GlobalSingletonEncoding


/-! G4b: common finite measure. No change to historical definitions.
Resampling is performed on a second independent copy of the same row product.
The conditional identities are stated as exact mass equalities, including
zero-mass fibers. Base masks use original-coordinate order; marker hide
masks retain the earlier descending serialization tc2bMask. -/
namespace GlobalSingletonEncoding

-- Generic product summation, specialized below to the actual enumerations.
theorem g4b_expand_mass {α : Type} (W : List α → Nat) (ws : List (List α)) : ∀ d : List α,
    massSum W (expandWords d ws) = massSum (fun a => massSum (fun xs => W (a::xs)) ws) d
  | [] => rfl
  | a::as => by
    simp only [expandWords,massSum_append,prependWords,massSum_map,g4b_expand_mass W ws as,massSum]

theorem g4b_scale_right {α : Type} (W : α → Nat) (c : Nat) (xs : List α) :
    massSum (fun x => W x*c) xs = massSum W xs*c := by
  calc
    _ = massSum (fun x => c*W x) xs := massSum_congr _ _ xs (fun x _ => Nat.mul_comm _ _)
    _ = c*massSum W xs := massSum_scale W c xs
    _ = _ := Nat.mul_comm _ _

theorem g4b_double_expand {α : Type} (W : List α → List α → Nat)
    (d : List α) (ws : List (List α)) :
    massSum (fun g => massSum (W g) (expandWords d ws)) (expandWords d ws) =
      massSum (fun a => massSum (fun b => massSum (fun gs => massSum (fun xs => W (a::gs) (b::xs)) ws) ws) d) d := by
  rw [g4b_expand_mass]
  apply massSum_congr
  intro a _
  calc
    _ = massSum (fun gs => massSum (fun b => massSum (fun xs => W (a::gs) (b::xs)) ws) d) ws := by
      apply massSum_congr
      intro gs _
      exact g4b_expand_mass (W (a::gs)) ws d
    _ = _ := bt_mass_swap (fun gs b => massSum (fun xs => W (a::gs) (b::xs)) ws) d ws

def g4bMix (f : Nat → Bool) : List Nat → List Nat → List Nat
  | g::gs, x::xs => (if f 0 then x else g)::g4bMix (fun r => f (r+1)) gs xs
  | _, _ => []

theorem g4b_mix_length : ∀ (g xs : List Nat) (f : Nat → Bool), g.length = xs.length →
    (g4bMix f g xs).length = g.length
  | [], _, _, _ => by rfl
  | _::_, [], _, h => by cases h
  | g::gs, x::xs, f, h => by
    change (g4bMix (fun r => f (r+1)) gs xs).length+1 = gs.length+1
    rw [g4b_mix_length gs xs _ (Nat.succ.inj h)]

theorem g4b_mix_lookup : ∀ (g xs : List Nat) (f : Nat → Bool) r, g.length = xs.length →
    tc2Lookup (g4bMix f g xs) r = (if f r then tc2Lookup xs r else tc2Lookup g r)
  | [], [], f, r, _ => by cases h : f r <;> rfl
  | [], _::_, _, _, h => by cases h
  | _::_, [], _, _, h => by cases h
  | g::gs, x::xs, f, 0, _ => by
    cases h : f 0 <;> simp only [g4bMix,tc2Lookup,h,Bool.false_eq_true,reduceIte]
  | g::gs, x::xs, f, r+1, h =>
    g4b_mix_lookup gs xs (fun j => f (j+1)) r (Nat.succ.inj h)

theorem g4b_lookup_none : ∀ (xs : List Nat) r, tc2Lookup xs r = none ↔ xs.length ≤ r
  | [], r => ⟨fun _ => Nat.zero_le r,fun _ => rfl⟩
  | x::xs, 0 => by
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_succ_le_zero xs.length h)
  | _::xs, r+1 => by
    change tc2Lookup xs r = none ↔ xs.length+1 ≤ r+1
    rw [g4b_lookup_none xs r]
    exact ⟨Nat.succ_le_succ, Nat.le_of_succ_le_succ⟩

theorem g4b_marker_length : ∀ ds xs, markerFit ds xs → xs.length = ds.length
  | [], [], _ => rfl
  | [], _::_, h => False.elim h
  | _::_, [], h => False.elim h
  | _::ds, _::xs, h => congrArg Nat.succ (g4b_marker_length ds xs h.2)

theorem g4b_world_length (ds : MarkerDomains) (xs : List Nat) (h : xs ∈ markerWorlds ds) :
    xs.length = ds.length := g4b_marker_length ds xs ((markerWorlds_mem ds xs).mp h)

theorem g4b_split_mix (f : Nat → Bool) (g xs : List Nat) (hl : g.length = xs.length) :
    tc2Split (g4bMix f g xs) f = tc2Split g f := by
  funext r
  cases hh : f r with
  | false => simp only [tc2Split,hh,Bool.false_eq_true,reduceIte,g4b_mix_lookup g xs f r hl]
  | true => simp only [tc2Split,hh,reduceIte]

def g4bHiddenAgree (ext : RCExternal) (xs ys : List Nat) : Prop :=
    ∀ r a, ext r = none → markerTest r a xs = markerTest r a ys

theorem g4b_test_lookup (xs ys : List Nat) (r a : Nat)
    (h : tc2Lookup xs r = tc2Lookup ys r) : markerTest r a xs = markerTest r a ys := by
  apply g3b_bool_eq
  rw [tc2_lookup_test,tc2_lookup_test,h]

theorem g4b_mix_hidden (f : Nat → Bool) (g xs : List Nat) (hl : g.length = xs.length) :
    g4bHiddenAgree (tc2Split g f) xs (g4bMix f g xs) := by
  intro r a he
  apply g4b_test_lookup
  rw [g4b_mix_lookup g xs f r hl]
  cases hf : f r with
  | true => rfl
  | false =>
    have hg : tc2Lookup g r = none := by
      simpa only [tc2Split,hf,Bool.false_eq_true,reduceIte] using he
    have hle := (g4b_lookup_none g r).mp hg
    have hx : tc2Lookup xs r = none := (g4b_lookup_none xs r).mpr (by rw [← hl]; exact hle)
    simp only [Bool.false_eq_true,reduceIte,hx,hg]

theorem g4b_action_congr (n : Nat) (ext : RCExternal) (active : Nat → Bool)
    (xs ys : List Nat) (h : g4bHiddenAgree ext xs ys) (os : List MarkerObservation) (p : RCAddress) :
    rcWorldAction n ext active xs os p = rcWorldAction n ext active ys os p := by
  cases ha : active p.1 with
  | false => simp only [rcWorldAction,ha,Bool.false_eq_true,reduceIte]
  | true =>
    cases he : ext p.1 with
    | some a => simp only [rcWorldAction,ha,reduceIte,he]
    | none =>
      cases hk : rcKnownAddr p.1 os with
      | none => simp only [rcWorldAction,ha,reduceIte,he,hk]
      | some a => simp only [rcWorldAction,ha,reduceIte,he,hk,h p.1 p.2 he]

theorem g4b_ask_hidden (n : Nat) (ext : RCExternal) (active : Nat → Bool) (xs : List Nat)
    (os : List MarkerObservation) (p : RCAddress) (h : rcWorldAction n ext active xs os p = .ask) :
    ext p.1 = none := by
  cases he : ext p.1 with
  | none => rfl
  | some a =>
    cases ha : active p.1 with
    | false => simp only [rcWorldAction,ha,Bool.false_eq_true,reduceIte] at h; cases h
    | true =>
      by_cases haddr : a = p.2
      · simp only [rcWorldAction,ha,reduceIte,he,ite_eq_left haddr] at h; cases h
      · simp only [rcWorldAction,ha,reduceIte,he,ite_eq_right haddr] at h; cases h

theorem g4b_scan_congr (n : Nat) (ext : RCExternal) (active : Nat → Bool)
    (xs ys : List Nat) (h : g4bHiddenAgree ext xs ys)
    (next next' : List MarkerObservation → Bool) (hc : ∀ os, next os = next' os) : ∀ ls os,
    rcScanWorld n ext active xs next ls os = rcScanWorld n ext active ys next' ls os
  | [], _ => rfl
  | p::ps, os => by
    have he := g4b_action_congr n ext active xs ys h os p
    cases ha : rcWorldAction n ext active xs os p with
    | skip =>
      have hb : rcWorldAction n ext active ys os p = .skip := he.symm.trans ha
      simpa only [rcScanWorld,ha,hb] using g4b_scan_congr n ext active xs ys h next next' hc ps os
    | abort =>
      have hb : rcWorldAction n ext active ys os p = .abort := he.symm.trans ha
      simp only [rcScanWorld,ha,hb]
    | ask =>
      have hb : rcWorldAction n ext active ys os p = .ask := he.symm.trans ha
      have ht := h p.1 p.2 (g4b_ask_hidden n ext active xs os p ha)
      simp only [rcScanWorld,ha,hb,ht]
      cases ht' : markerTest p.1 p.2 ys with
      | true => simpa only [ht',reduceIte] using hc (os++[⟨p.1,p.2,true⟩])
      | false => simpa only [ht',Bool.false_eq_true,reduceIte] using
          g4b_scan_congr n ext active xs ys h next next' hc ps (os++[⟨p.1,p.2,false⟩])

theorem g4b_rcWorld_congr (n : Nat) (ext : RCExternal) (active : Nat → Bool) (F : List RCTerm)
    (xs ys : List Nat) (h : g4bHiddenAgree ext xs ys) : ∀ s U os,
    rcWorld n ext active F xs s U os = rcWorld n ext active F ys s U os
  | 0, _, _ => rfl
  | s+1, U, os => by
    cases hf : rcFirst ext active U os F with
    | none => simp only [rcWorld,hf]
    | some t =>
      simp only [rcWorld,hf]
      exact g4b_scan_congr n ext active xs ys h _ _
        (fun hs => g4b_rcWorld_congr n ext active F xs ys h s (t.pos++U) hs) t.neg os

theorem g4b_reach_congr (n rows : Nat) (ext : RCExternal) (active : List Bool → Nat → Bool)
    (F : List G3Term) (xs ys : List Nat) (h : g4bHiddenAgree ext xs ys) (s : Nat) (mask : List Bool) :
    g3ReachProcess n rows ext active F xs s mask = g3ReachProcess n rows ext active F ys s mask := by
  unfold g3ReachProcess
  have he : (fun b => g3Fits mask b && rcWorld rows ext (active b) (g3Formula F b) xs s [] []) =
      (fun b => g3Fits mask b && rcWorld rows ext (active b) (g3Formula F b) ys s [] []) := by
    funext b
    rw [g4b_rcWorld_congr rows ext (active b) (g3Formula F b) xs ys h s [] []]
  rw [he]

def g4bPadA (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s rows : Nat)
    (ext : RCExternal) (val : List Bool → Nat → Bool) (xs : List Nat) (mask : List Bool) : Bool :=
  Fs.any (fun F => g3ReachProcess mask.length rows ext (g3bActive val K)
    (g3bFormula val F) xs s mask)

theorem g4b_pad_congr (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s rows : Nat)
    (ext : RCExternal) (val : List Bool → Nat → Bool) (xs ys : List Nat) (mask : List Bool)
    (h : g4bHiddenAgree ext xs ys) :
    g4bPadA K Fs s rows ext val xs mask = g4bPadA K Fs s rows ext val ys mask := by
  unfold g4bPadA
  have he : (fun F => g3ReachProcess mask.length rows ext (g3bActive val K) (g3bFormula val F) xs s mask) =
      (fun F => g3ReachProcess mask.length rows ext (g3bActive val K) (g3bFormula val F) ys s mask) :=
    funext (fun F => g4b_reach_congr mask.length rows ext (g3bActive val K) (g3bFormula val F) xs ys h s mask)
  rw [he]

theorem g4b_pad_is_mixed (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat)
    (val : List Bool → Nat → Bool) (g xs : List Nat) (mask hide : List Bool) (hl : g.length = xs.length) :
    g4bPadA K Fs s g.length (tc2Split g (tc2bMask hide)) val xs mask =
      g4RestrictedA K Fs s ⟨g4bMix (tc2bMask hide) g xs,mask,val⟩ hide := by
  rw [g4b_pad_congr K Fs s g.length (tc2Split g (tc2bMask hide)) val xs _ mask
    (g4b_mix_hidden (tc2bMask hide) g xs hl)]
  change g4bPadA K Fs s g.length (tc2Split g (tc2bMask hide)) val
    (g4bMix (tc2bMask hide) g xs) mask =
    g4bPadA K Fs s (g4bMix (tc2bMask hide) g xs).length
      (tc2Split (g4bMix (tc2bMask hide) g xs) (tc2bMask hide)) val
      (g4bMix (tc2bMask hide) g xs) mask
  rw [g4b_mix_length g xs _ hl,g4b_split_mix _ g xs hl]

-- Exact product resampling. This works with unequal row-domain sizes and
-- even with duplicate/empty domains; uniform probability needs ND/nonempty.
theorem g4b_head_mass (d : List Nat) (W : Nat → Nat) (h : Bool) :
    massSum (fun a => massSum (fun b => W (if h then b else a)) d) d = d.length*massSum W d := by
  cases h with
  | false =>
    simp only [Bool.false_eq_true,reduceIte,massSum_const]
    rw [g4b_scale_right,Nat.mul_comm]
  | true =>
    simp only [reduceIte,massSum_const,Nat.mul_comm]

theorem g4b_mix_mass : ∀ (ds : MarkerDomains) (f : Nat → Bool) (W : List Nat → Nat),
    massSum (fun g => massSum (fun xs => W (g4bMix f g xs)) (markerWorlds ds)) (markerWorlds ds) =
      markerCount ds * massSum W (markerWorlds ds)
  | [], _, _ => by simp only [markerWorlds,markerCount,massSum,g4bMix,Nat.add_zero,Nat.one_mul]
  | d::ds, f, W => by
    change massSum (fun g => massSum (fun xs => W (g4bMix f g xs)) (expandWords d (markerWorlds ds)))
      (expandWords d (markerWorlds ds)) = d.length*markerCount ds*massSum W (expandWords d (markerWorlds ds))
    rw [g4b_double_expand]
    calc
      _ = massSum (fun a => massSum (fun b => markerCount ds *
          massSum (fun tail => W ((if f 0 then b else a)::tail)) (markerWorlds ds)) d) d := by
        apply massSum_congr
        intro a _
        apply massSum_congr
        intro b _
        exact g4b_mix_mass ds (fun r => f (r+1)) (fun tail => W ((if f 0 then b else a)::tail))
      _ = markerCount ds * massSum (fun a => massSum (fun b =>
          massSum (fun tail => W ((if f 0 then b else a)::tail)) (markerWorlds ds)) d) d := by
        calc
          _ = massSum (fun a => markerCount ds * massSum (fun b =>
              massSum (fun tail => W ((if f 0 then b else a)::tail)) (markerWorlds ds)) d) d := by
            apply massSum_congr
            intro a _
            exact massSum_scale _ _ d
          _ = _ := massSum_scale _ _ d
      _ = _ := by
        rw [g4b_head_mass d (fun a => massSum (fun tail => W (a::tail)) (markerWorlds ds)) (f 0),
          g4b_expand_mass W (markerWorlds ds) d]
        ac_rfl

def g4bIndicator (b : Bool) : Nat := if b then 1 else 0

/-- E is any weight depending only on the exposed snapshot. In particular
E can select one exact exterior fiber. This equality identifies the actual
restricted-event mass with the padded independent law used in G3b. -/
theorem g4b_conditional_marker_mass (ds : MarkerDomains) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (s : Nat) (val : List Bool → Nat → Bool)
    (mask hide : List Bool) (E : RCExternal → Nat) :
    massSum (fun g => massSum (fun xs => E (tc2Split g (tc2bMask hide)) *
      g4bIndicator (g4bPadA K Fs s ds.length (tc2Split g (tc2bMask hide)) val xs mask))
      (markerWorlds ds)) (markerWorlds ds) = markerCount ds *
      massSum (fun g => E (tc2Split g (tc2bMask hide)) *
        g4bIndicator (g4RestrictedA K Fs s ⟨g,mask,val⟩ hide)) (markerWorlds ds) := by
  let W := fun g => E (tc2Split g (tc2bMask hide)) *
    g4bIndicator (g4RestrictedA K Fs s ⟨g,mask,val⟩ hide)
  calc
    _ = massSum (fun g => massSum (fun xs => W (g4bMix (tc2bMask hide) g xs)) (markerWorlds ds)) (markerWorlds ds) := by
      apply massSum_congr
      intro g hg
      apply massSum_congr
      intro xs hx
      have hgl := g4b_world_length ds g hg
      have hxl := g4b_world_length ds xs hx
      have hl := hgl.trans hxl.symm
      have he := g4b_pad_is_mixed K Fs s val g xs mask hide hl
      rw [hgl] at he
      dsimp only [W]
      rw [g4b_split_mix _ g xs hl,he]
    _ = _ := g4b_mix_mass ds (tc2bMask hide) W

-- Independent global thinning, projected to the prior surviving rows.
def g4bProject : List Bool → List Bool → List Bool
  | true::ss,b::bs => b::g4bProject ss bs
  | false::ss,_::bs => g4bProject ss bs
  | _,_ => []

def g4bFixedCount : List Bool → Nat
  | [] => 0
  | false::ss => g4bFixedCount ss+1
  | true::ss => g4bFixedCount ss

theorem g4b_counts : ∀ surv, g4FreeCount surv + g4bFixedCount surv = surv.length
  | [] => rfl
  | b::bs => by
    have ih := g4b_counts bs
    cases b <;> simp only [g4FreeCount,g4bFixedCount,List.length_cons] <;> omega

theorem g4b_project_length : ∀ surv mask, surv.length = mask.length →
    (g4bProject surv mask).length = g4FreeCount surv
  | [],_,_ => rfl
  | _::_,[],h => by cases h
  | b::bs,x::xs,h => by
    have ht := g4b_project_length bs xs (Nat.succ.inj h)
    cases b <;> simp only [g4bProject,g4FreeCount,List.length_cons,ht]

def g4bMaskMass (z o n : Nat) (V : List Bool → Nat) : Nat :=
  massSum (fun m => wordWeight (tcWeight z o) m * V m) (finiteWords [false,true] n)

theorem g4b_mask_step (z o n : Nat) (V : List Bool → Nat) :
    g4bMaskMass z o (n+1) V = z*g4bMaskMass z o n (fun bs => V (false::bs)) +
      o*g4bMaskMass z o n (fun bs => V (true::bs)) := by
  unfold g4bMaskMass
  rw [finiteWords,g4b_expand_mass]
  change massSum (fun bs => wordWeight (tcWeight z o) (false::bs)*V (false::bs)) (finiteWords [false,true] n) +
    (massSum (fun bs => wordWeight (tcWeight z o) (true::bs)*V (true::bs)) (finiteWords [false,true] n)+0) = _
  simp only [wordWeight,tcWeight,Bool.false_eq_true,reduceIte,Nat.mul_assoc,Nat.add_zero,massSum_scale]

theorem g4b_mask_bool (z o n : Nat) (P : List Bool → Bool) :
    g4bMaskMass z o n (fun m => g4bIndicator (P m)) = tcBoolMass z o n P := by
  unfold g4bMaskMass tcBoolMass
  apply massSum_congr
  intro m _
  cases hb : P m <;> simp only [g4bIndicator,hb,Bool.false_eq_true,reduceIte,Nat.mul_zero,Nat.mul_one]

theorem g4b_mask_total (z o n : Nat) : g4bMaskMass z o n (fun _ => 1) = (z+o)^n := by
  unfold g4bMaskMass
  simp only [Nat.mul_one,tc_total_mass]

theorem g4b_project_mass (z o : Nat) : ∀ surv (V : List Bool → Nat),
    g4bMaskMass z o surv.length (fun m => V (g4bProject surv m)) =
      (z+o)^(g4bFixedCount surv)*g4bMaskMass z o (g4FreeCount surv) V
  | [], V => by simp only [List.length_nil,g4bFixedCount,g4FreeCount,Nat.pow_zero,Nat.one_mul,g4bMaskMass,finiteWords,massSum,wordWeight,g4bProject,Nat.add_zero]
  | false::ss, V => by
    simp only [List.length_cons,g4b_mask_step,g4bProject,g4bFixedCount,g4FreeCount]
    rw [g4b_project_mass z o ss V,Nat.pow_succ]
    rw [← Nat.add_mul]
    ac_rfl
  | true::ss, V => by
    simp only [List.length_cons,g4b_mask_step,g4bProject,g4bFixedCount,g4FreeCount]
    rw [g4b_project_mass z o ss (fun bs => V (false::bs)),g4b_project_mass z o ss (fun bs => V (true::bs))]
    rw [Nat.mul_add]
    ac_rfl

/-- Projection is the exact pushforward for the actual success predicate.
No uniformity assertion about surviving dimension is used. -/
theorem g4b_project_bool_mass (z o : Nat) (surv : List Bool) (P : List Bool → Bool) :
    tcBoolMass z o surv.length (fun m => P (g4bProject surv m)) =
      (z+o)^(g4bFixedCount surv)*tcBoolMass z o (g4FreeCount surv) P := by
  have h := g4b_project_mass z o surv (fun m => g4bIndicator (P m))
  rw [g4b_mask_bool z o surv.length (fun m => P (g4bProject surv m)),
    g4b_mask_bool z o (g4FreeCount surv) P] at h
  exact h

-- Weighted mask integrals, allowing Fubini without a real-valued measure API.
theorem g4b_mask_congr (z o n : Nat) (V W : List Bool → Nat)
    (h : ∀ m, m ∈ finiteWords [false,true] n → V m = W m) :
    g4bMaskMass z o n V = g4bMaskMass z o n W := by
  unfold g4bMaskMass
  apply massSum_congr
  intro m hm
  rw [h m hm]

theorem g4b_mask_mono (z o n : Nat) (V W : List Bool → Nat)
    (h : ∀ m, m ∈ finiteWords [false,true] n → V m ≤ W m) :
    g4bMaskMass z o n V ≤ g4bMaskMass z o n W := by
  unfold g4bMaskMass
  apply tcMass_mono
  intro m hm
  exact Nat.mul_le_mul_left _ (h m hm)

theorem g4b_mask_scale (z o n c : Nat) (V : List Bool → Nat) :
    g4bMaskMass z o n (fun m => c*V m) = c*g4bMaskMass z o n V := by
  unfold g4bMaskMass
  calc
    _ = massSum (fun m => c*(wordWeight (tcWeight z o) m*V m)) (finiteWords [false,true] n) := by
      apply massSum_congr
      intro m _
      change wordWeight (tcWeight z o) m * (c * V m) = c * (wordWeight (tcWeight z o) m * V m)
      ac_rfl
    _ = _ := massSum_scale _ _ _

theorem g4b_mask_swap {α : Type} (z o n : Nat) (xs : List α) (V : α → List Bool → Nat) :
    massSum (fun x => g4bMaskMass z o n (V x)) xs =
      g4bMaskMass z o n (fun m => massSum (fun x => V x m) xs) := by
  unfold g4bMaskMass
  rw [bt_mass_swap (fun x m => wordWeight (tcWeight z o) m*V x m) (finiteWords [false,true] n) xs]
  apply massSum_congr
  intro m _
  exact massSum_scale _ _ _

theorem g4b_mask_const (z o n c : Nat) : g4bMaskMass z o n (fun _ => c) = (z+o)^n*c := by
  unfold g4bMaskMass
  rw [g4b_scale_right,tc_total_mass]

theorem g4b_indicator_le (b : Bool) : g4bIndicator b ≤ 1 := by cases b <;> decide

theorem g4b_any_indicator_le {α : Type} (p : α → Bool) : ∀ xs : List α,
    g4bIndicator (xs.any p) ≤ massSum (fun x => g4bIndicator (p x)) xs
  | [] => Nat.le_refl 0
  | x::xs => by
    have ih := g4b_any_indicator_le p xs
    cases h : p x with
    | true => simp only [List.any_cons,h,Bool.true_or,g4bIndicator,reduceIte,massSum]; omega
    | false => simpa only [List.any_cons,h,Bool.false_or,g4bIndicator,Bool.false_eq_true,reduceIte,massSum,Nat.zero_add] using ih

/-- The common-law identity also holds under any independent global thinning.
The external weight may be a fiber selector, so this is not just an identity
of unconditional success probabilities. -/
theorem g4b_projected_marker_mass (ds : MarkerDomains) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (s z o : Nat) (val : List Bool → Nat → Bool)
    (surv hide : List Bool) (E : RCExternal → Nat) :
    massSum (fun g => massSum (fun xs => g4bMaskMass z o surv.length (fun m =>
      E (tc2Split g (tc2bMask hide))*g4bIndicator (g4bPadA K Fs s ds.length
        (tc2Split g (tc2bMask hide)) val xs (g4bProject surv m)))) (markerWorlds ds)) (markerWorlds ds) =
      markerCount ds * massSum (fun g => g4bMaskMass z o surv.length (fun m =>
        E (tc2Split g (tc2bMask hide))*g4bIndicator (g4RestrictedA K Fs s ⟨g,g4bProject surv m,val⟩ hide))) (markerWorlds ds) := by
  let worlds := markerWorlds ds
  let P := fun g xs m => E (tc2Split g (tc2bMask hide))*g4bIndicator (g4bPadA K Fs s ds.length
    (tc2Split g (tc2bMask hide)) val xs (g4bProject surv m))
  let A := fun g m => E (tc2Split g (tc2bMask hide))*g4bIndicator (g4RestrictedA K Fs s ⟨g,g4bProject surv m,val⟩ hide)
  change massSum (fun g => massSum (fun xs => g4bMaskMass z o surv.length (P g xs)) worlds) worlds =
    markerCount ds*massSum (fun g => g4bMaskMass z o surv.length (A g)) worlds
  calc
    _ = massSum (fun g => g4bMaskMass z o surv.length (fun m => massSum (fun xs => P g xs m) worlds)) worlds := by
      apply massSum_congr
      intro g _
      exact g4b_mask_swap z o surv.length worlds (P g)
    _ = g4bMaskMass z o surv.length (fun m => massSum (fun g => massSum (fun xs => P g xs m) worlds) worlds) :=
      g4b_mask_swap z o surv.length worlds _
    _ = g4bMaskMass z o surv.length (fun m => markerCount ds*massSum (fun g => A g m) worlds) := by
      apply g4b_mask_congr
      intro m _
      exact g4b_conditional_marker_mass ds K Fs s val (g4bProject surv m) hide E
    _ = _ := by rw [g4b_mask_scale,← g4b_mask_swap z o surv.length worlds A]

/-- The G3b upper estimate for an entire batch, not a supplied union estimate. -/
theorem g4b_padded_bound (n k d w s L : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (ds : MarkerDomains) (C : List RCAddress) (ext : RCExternal) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (val : List Bool → Nat → Bool)
    (hsize : ∀ F, F ∈ Fs → F.length ≤ 2^k)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hbatch : ∀ P, P ∈ g4LowerBatch C ((w+1)*s) ext K Fs → ∃ tree, g3TreeOK n d (fun b => g3bEval (val b) P) tree)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length) :
    L^s * massSum (fun xs => g4bMaskMass (4*((k+1+w)*d)-1) 1 n
      (fun m => g4bIndicator (g4bPadA K Fs s ds.length ext val xs m))) (markerWorlds ds) ≤
      Fs.length*(4*w)^s*(4*((k+1+w)*d))^n*markerCount ds := by
  let Q := 4*((k+1+w)*d)
  let worlds := markerWorlds ds
  let P := fun F xs m => g4bIndicator (g3ReachProcess m.length ds.length ext (g3bActive val K) (g3bFormula val F) xs s m)
  let V := fun F xs => g4bMaskMass (Q-1) 1 n (P F xs)
  have hu : massSum (fun xs => g4bMaskMass (Q-1) 1 n
      (fun m => g4bIndicator (g4bPadA K Fs s ds.length ext val xs m))) worlds ≤
      massSum (fun F => massSum (V F) worlds) Fs := by
    calc
      _ ≤ massSum (fun xs => g4bMaskMass (Q-1) 1 n (fun m => massSum (fun F => P F xs m) Fs)) worlds := by
        apply tcMass_mono
        intro xs _
        apply g4b_mask_mono
        intro m _
        exact g4b_any_indicator_le (fun F => g3ReachProcess m.length ds.length ext (g3bActive val K) (g3bFormula val F) xs s m) Fs
      _ = massSum (fun xs => massSum (fun F => V F xs) Fs) worlds := by
        apply massSum_congr
        intro xs _
        exact (g4b_mask_swap (Q-1) 1 n Fs (fun F => P F xs)).symm
      _ = _ := bt_mass_swap (fun xs F => V F xs) Fs worlds
  have hb : ∀ F, F ∈ Fs → L^s*massSum (V F) worlds ≤ (4*w)^s*Q^n*markerCount ds := by
    intro F hF
    have he : massSum (V F) worlds = massSum (fun xs => tcBoolMass (Q-1) 1 n
        (g3ReachProcess n ds.length ext (g3bActive val K) (g3bFormula val F) xs s)) worlds := by
      apply massSum_congr
      intro xs _
      dsimp only [V]
      rw [← g4b_mask_bool]
      apply g4b_mask_congr
      intro m hmem
      have hl := ((finiteWords_mem [false,true] n m).mp hmem).1
      dsimp only [P]
      rw [hl]
    rw [he]
    exact g3b_symbolic_process_bound n k d w s L hd hm ds C ext K F val
      (hsize F hF) (hw F hF) (hC F hF)
      (fun P hP => hbatch P ((g4_batch_member C ((w+1)*s) ext K Fs P).mpr ⟨F,hF,hP⟩)) hn hL
  change L^s*massSum (fun xs => g4bMaskMass (Q-1) 1 n
    (fun m => g4bIndicator (g4bPadA K Fs s ds.length ext val xs m))) worlds ≤ Fs.length*(4*w)^s*Q^n*markerCount ds
  calc
    _ ≤ L^s*massSum (fun F => massSum (V F) worlds) Fs := Nat.mul_le_mul_left _ hu
    _ = massSum (fun F => L^s*massSum (V F) worlds) Fs := (massSum_scale _ _ _).symm
    _ ≤ massSum (fun _ => (4*w)^s*Q^n*markerCount ds) Fs := tcMass_mono _ _ Fs hb
    _ = _ := by rw [massSum_const]; ac_rfl

theorem g4b_Q_positive (k d w : Nat) (hd : 0 < d) : 0 < 4*((k+1+w)*d) :=
  Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hd)

/-- One actual lower state, with a fixed original-row survival mask.
The original full mask always has the same length, regardless of the
realized surviving dimension. -/
theorem g4b_padded_projected_bound (k d w s L : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (ds : MarkerDomains) (C : List RCAddress) (ext : RCExternal) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (val : List Bool → Nat → Bool) (surv : List Bool)
    (hsize : ∀ F, F ∈ Fs → F.length ≤ 2^k)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hbatch : ∀ P, P ∈ g4LowerBatch C ((w+1)*s) ext K Fs → ∃ tree,
      g3TreeOK (g4FreeCount surv) d (fun b => g3bEval (val b) P) tree)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length) :
    L^s*massSum (fun xs => g4bMaskMass (4*((k+1+w)*d)-1) 1 surv.length
      (fun m => g4bIndicator (g4bPadA K Fs s ds.length ext val xs (g4bProject surv m)))) (markerWorlds ds) ≤
      Fs.length*(4*w)^s*(4*((k+1+w)*d))^surv.length*markerCount ds := by
  let Q := 4*((k+1+w)*d)
  have hQ : 1 ≤ Q := g4b_Q_positive k d w hd
  have hq : Q-1+1=Q := Nat.sub_add_cancel hQ
  let V := fun xs m => g4bIndicator (g4bPadA K Fs s ds.length ext val xs m)
  have he : massSum (fun xs => g4bMaskMass (Q-1) 1 surv.length (fun m => V xs (g4bProject surv m))) (markerWorlds ds) =
      Q^(g4bFixedCount surv)*massSum (fun xs => g4bMaskMass (Q-1) 1 (g4FreeCount surv) (V xs)) (markerWorlds ds) := by
    calc
      _ = massSum (fun xs => Q^(g4bFixedCount surv)*g4bMaskMass (Q-1) 1 (g4FreeCount surv) (V xs)) (markerWorlds ds) := by
        apply massSum_congr
        intro xs _
        have h := g4b_project_mass (Q-1) 1 surv (V xs)
        rw [hq] at h
        exact h
      _ = _ := massSum_scale _ _ _
  have hb := g4b_padded_bound (g4FreeCount surv) k d w s L hd hm ds C ext K Fs val hsize hw hC hbatch hn hL
  change L^s*massSum (fun xs => g4bMaskMass (Q-1) 1 surv.length (fun m => V xs (g4bProject surv m))) (markerWorlds ds) ≤ _
  rw [he]
  calc
    _ = Q^(g4bFixedCount surv)*(L^s*massSum (fun xs => g4bMaskMass (Q-1) 1 (g4FreeCount surv) (V xs)) (markerWorlds ds)) := by ac_rfl
    _ ≤ Q^(g4bFixedCount surv)*(Fs.length*(4*w)^s*Q^(g4FreeCount surv)*markerCount ds) := Nat.mul_le_mul_left _ hb
    _ = _ := by
      have hpow : Q^(g4FreeCount surv)*Q^(g4bFixedCount surv) = Q^surv.length := by
        rw [← Nat.pow_add,g4b_counts]
      calc
        _ = Fs.length*(4*w)^s*(Q^(g4FreeCount surv)*Q^(g4bFixedCount surv))*markerCount ds := by ac_rfl
        _ = _ := by rw [hpow]

-- Positivity is a requirement only for interpreting/cancelling a mass.
theorem g4b_marker_positive : ∀ ds : MarkerDomains,
    (∀ r, r < ds.length → 0 < (markerDomain ds r).length) → 0 < markerCount ds
  | [], _ => by decide
  | d::ds, h => by
    have hh : 0 < d.length := h 0 (by simp only [List.length_cons]; omega)
    have ht : ∀ r, r < ds.length → 0 < (markerDomain ds r).length := by
      intro r hr
      exact h (r+1) (by simp only [List.length_cons]; omega)
    exact Nat.mul_pos hh (g4b_marker_positive ds ht)

/-! One lower law for both Event A and Event B. A lower state retains the
original-row survival mask and a valuation on its compressed cube. The
induction in G4c must supply this list, its weights and lower certificates. -/
structure G4BLower where
  survivors : List Bool
  val : List Bool → Nat → Bool

def g4bOutcome (l : G4BLower) (g : List Nat) (m : List Bool) : G4LayerOutcome :=
  ⟨g,g4bProject l.survivors m,l.val⟩

def g4bLowerBad (low : List G4BLower) (W : G4BLower → Nat)
    (good : G4BLower → RCExternal → Bool) (ext : RCExternal) : Nat :=
  massSum (fun l => W l*g4bIndicator (!(good l ext))) low

def g4bLayerMass (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains) (Q N : Nat)
    (V : G4BLower → List Nat → List Bool → Nat) : Nat :=
  massSum (fun l => W l*massSum (fun g => g4bMaskMass (Q-1) 1 N (V l g)) (markerWorlds ds)) low

def g4bPaddedMass (ds : MarkerDomains) (Q N : Nat) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (s : Nat) (ext : RCExternal) (l : G4BLower) : Nat :=
  massSum (fun xs => g4bMaskMass (Q-1) 1 N (fun m => g4bIndicator
    (g4bPadA K Fs s ds.length ext l.val xs (g4bProject l.survivors m)))) (markerWorlds ds)

def g4bBatchCert (d w s : Nat) (C : List RCAddress) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (l : G4BLower) (ext : RCExternal) : Prop :=
  ∀ P, P ∈ g4LowerBatch C ((w+1)*s) ext K Fs → ∃ tree,
    g3TreeOK (g4FreeCount l.survivors) d (fun b => g3bEval (l.val b) P) tree

theorem g4b_layer_scale (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains) (Q N c : Nat)
    (V : G4BLower → List Nat → List Bool → Nat) :
    g4bLayerMass low W ds Q N (fun l g m => c*V l g m) = c*g4bLayerMass low W ds Q N V := by
  unfold g4bLayerMass
  calc
    _ = massSum (fun l => W l*(c*massSum (fun g => g4bMaskMass (Q-1) 1 N (V l g)) (markerWorlds ds))) low := by
      apply massSum_congr
      intro l _
      congr 1
      simp only [g4b_mask_scale,massSum_scale]
    _ = massSum (fun l => c*(W l*massSum (fun g => g4bMaskMass (Q-1) 1 N (V l g)) (markerWorlds ds))) low := by
      apply massSum_congr
      intro l _
      ac_rfl
    _ = _ := massSum_scale _ _ _

theorem g4b_layer_mono (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains) (Q N : Nat)
    (V U : G4BLower → List Nat → List Bool → Nat)
    (h : ∀ l, l ∈ low → ∀ g, g ∈ markerWorlds ds → ∀ m, m ∈ finiteWords [false,true] N → V l g m ≤ U l g m) :
    g4bLayerMass low W ds Q N V ≤ g4bLayerMass low W ds Q N U := by
  unfold g4bLayerMass
  apply tcMass_mono
  intro l hl
  apply Nat.mul_le_mul_left
  apply tcMass_mono
  intro g hg
  exact g4b_mask_mono _ _ _ _ _ (h l hl g hg)

theorem g4b_padded_total_bound (ds : MarkerDomains) (Q N : Nat) (hQ : 1 ≤ Q)
    (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat) (ext : RCExternal) (l : G4BLower) :
    g4bPaddedMass ds Q N K Fs s ext l ≤ Q^N*markerCount ds := by
  unfold g4bPaddedMass
  calc
    _ ≤ massSum (fun _ => g4bMaskMass (Q-1) 1 N (fun _ => 1)) (markerWorlds ds) := by
      apply tcMass_mono
      intro xs _
      apply g4b_mask_mono
      intro m _
      exact g4b_indicator_le _
    _ = _ := by simp only [g4b_mask_total,Nat.sub_add_cancel hQ,massSum_const,markerWorlds_length]

/-- The lower failure budget is charged once for the entire batch. It is
uniform in ext, not an independence assumption about the successful event. -/
theorem g4b_fixed_exterior_bound (N k d w s L den num : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (low : List G4BLower) (W : G4BLower → Nat) (good : G4BLower → RCExternal → Bool)
    (ds : MarkerDomains) (C : List RCAddress) (ext : RCExternal) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm))
    (hN : ∀ l, l ∈ low → l.survivors.length = N)
    (hsize : ∀ F, F ∈ Fs → F.length ≤ 2^k)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hcert : ∀ l, l ∈ low → good l ext = true → g4bBatchCert d w s C K Fs l ext)
    (hprob : den*g4bLowerBad low W good ext ≤ num*massSum W low)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length) :
    den*L^s*massSum (fun l => W l*g4bPaddedMass ds (4*((k+1+w)*d)) N K Fs s ext l) low ≤
      (den*(Fs.length*(4*w)^s)+num*L^s)*massSum W low*((4*((k+1+w)*d))^N*markerCount ds) := by
  let Q := 4*((k+1+w)*d)
  let Z := Q^N*markerCount ds
  let J := Fs.length*(4*w)^s
  let I := fun l => g4bIndicator (!(good l ext))
  let V := g4bPaddedMass ds Q N K Fs s ext
  have hQ : 1 ≤ Q := g4b_Q_positive k d w hd
  have hp : ∀ l, l ∈ low → L^s*V l ≤ Z*(J+L^s*I l) := by
    intro l hl
    cases hg : good l ext with
    | true =>
      have hb := g4b_padded_projected_bound k d w s L hd hm ds C ext K Fs l.val l.survivors
        hsize hw hC (hcert l hl hg) hn hL
      rw [hN l hl] at hb
      have hi : I l = 0 := by simp only [I,hg,Bool.not_true,g4bIndicator,Bool.false_eq_true,reduceIte]
      rw [hi,Nat.mul_zero,Nat.add_zero]
      dsimp only [V,Z,J,Q]
      simpa only [g4bPaddedMass,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hb
    | false =>
      have ht : V l ≤ Z := g4b_padded_total_bound ds Q N hQ K Fs s ext l
      have hi : I l = 1 := by simp only [I,hg,Bool.not_false,g4bIndicator,reduceIte]
      rw [hi,Nat.mul_one]
      calc
        _ ≤ L^s*Z := Nat.mul_le_mul_left _ ht
        _ = Z*L^s := Nat.mul_comm _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hs := tcMass_mono (fun l => L^s*(W l*V l)) (fun l => W l*(Z*(J+L^s*I l))) low
    (fun l hl => by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (W l) (hp l hl))
  rw [massSum_scale] at hs
  have he : massSum (fun l => W l*(Z*(J+L^s*I l))) low =
      Z*(J*massSum W low+L^s*g4bLowerBad low W good ext) := by
    calc
      _ = massSum (fun l => Z*(J*W l+L^s*(W l*I l))) low := by
        apply massSum_congr
        intro l _
        rw [Nat.mul_add Z, Nat.mul_add (W l), Nat.mul_add Z]
        ac_rfl
      _ = _ := by rw [massSum_scale,tcMass_add,massSum_scale,massSum_scale] <;> rfl
  rw [he] at hs
  change den*L^s*massSum (fun l => W l*V l) low ≤ (den*J+num*L^s)*massSum W low*Z
  calc
    _ = den*(L^s*massSum (fun l => W l*V l) low) := by ac_rfl
    _ ≤ den*(Z*(J*massSum W low+L^s*g4bLowerBad low W good ext)) := Nat.mul_le_mul_left _ hs
    _ = Z*(den*J*massSum W low+L^s*(den*g4bLowerBad low W good ext)) := by
      rw [Nat.mul_add Z,Nat.mul_add den,Nat.mul_add Z]
      ac_rfl
    _ ≤ Z*(den*J*massSum W low+L^s*(num*massSum W low)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hprob) _)
    _ = _ := by rw [Nat.add_mul]; ac_rfl

/-- Averaging the padded law over actual exterior snapshots gives exactly
M times the actual layer measure. The multiplication by M is cancelled
only when it is positive. -/
theorem g4b_layer_resampling (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N : Nat) (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat) (hide : List Bool)
    (hN : ∀ l, l ∈ low → l.survivors.length = N) :
    massSum (fun g => massSum (fun l => W l*g4bPaddedMass ds Q N K Fs s
      (tc2Split g (tc2bMask hide)) l) low) (markerWorlds ds) =
      markerCount ds*g4bLayerMass low W ds Q N
        (fun l g m => g4bIndicator (g4RestrictedA K Fs s (g4bOutcome l g m) hide)) := by
  let worlds := markerWorlds ds
  let P := fun l g => g4bPaddedMass ds Q N K Fs s (tc2Split g (tc2bMask hide)) l
  let A := fun l g m => g4bIndicator (g4RestrictedA K Fs s (g4bOutcome l g m) hide)
  calc
    _ = massSum (fun l => massSum (fun g => W l*P l g) worlds) low :=
      bt_mass_swap (fun g l => W l*P l g) low worlds
    _ = massSum (fun l => W l*massSum (P l) worlds) low := by
      apply massSum_congr
      intro l _
      exact massSum_scale _ _ _
    _ = massSum (fun l => W l*(markerCount ds*massSum (fun g => g4bMaskMass (Q-1) 1 N (A l g)) worlds)) low := by
      apply massSum_congr
      intro l hl
      have h := g4b_projected_marker_mass ds K Fs s (Q-1) 1 l.val l.survivors hide (fun _ => 1)
      simp only [Nat.one_mul,hN l hl] at h
      exact congrArg (fun x => W l*x) h
    _ = _ := by
      unfold g4bLayerMass
      rw [← massSum_scale]
      apply massSum_congr
      intro l _
      ac_rfl

def g4bRestrictedMass (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N : Nat) (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat) (hide : List Bool) : Nat :=
  g4bLayerMass low W ds Q N (fun l g m => g4bIndicator (g4RestrictedA K Fs s (g4bOutcome l g m) hide))

theorem g4b_fixed_hide_bound (N k d w s L den num : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (low : List G4BLower) (W : G4BLower → Nat) (good : G4BLower → RCExternal → Bool)
    (ds : MarkerDomains) (C : List RCAddress) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (hide : List Bool)
    (hN : ∀ l, l ∈ low → l.survivors.length = N)
    (hsize : ∀ F, F ∈ Fs → F.length ≤ 2^k)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hcert : ∀ ext l, l ∈ low → good l ext = true → g4bBatchCert d w s C K Fs l ext)
    (hprob : ∀ ext, den*g4bLowerBad low W good ext ≤ num*massSum W low)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length)
    (hM : 0 < markerCount ds) :
    den*L^s*g4bRestrictedMass low W ds (4*((k+1+w)*d)) N K Fs s hide ≤
      (den*(Fs.length*(4*w)^s)+num*L^s)*massSum W low*((4*((k+1+w)*d))^N*markerCount ds) := by
  let Q := 4*((k+1+w)*d)
  let V := fun g => massSum (fun l => W l*g4bPaddedMass ds Q N K Fs s (tc2Split g (tc2bMask hide)) l) low
  let B := (den*(Fs.length*(4*w)^s)+num*L^s)*massSum W low*(Q^N*markerCount ds)
  have hb : ∀ g, g ∈ markerWorlds ds → den*L^s*V g ≤ B := by
    intro g _
    exact g4b_fixed_exterior_bound N k d w s L den num hd hm low W good ds C (tc2Split g (tc2bMask hide)) K Fs
      hN hsize hw hC (hcert _) (hprob _) hn hL
  have hs := tcMass_mono (fun g => (den*L^s)*V g) (fun _ => B) (markerWorlds ds) hb
  rw [massSum_scale,massSum_const,markerWorlds_length] at hs
  have he := g4b_layer_resampling low W ds Q N K Fs s hide hN
  change massSum V (markerWorlds ds) = markerCount ds*g4bRestrictedMass low W ds Q N K Fs s hide at he
  rw [he] at hs
  apply cancel_positive_factor (markerCount ds) _ _ hM
  change markerCount ds*(den*L^s*g4bRestrictedMass low W ds Q N K Fs s hide) ≤ markerCount ds*B
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hs

-- Hide masks and original thinning masks are independent factors, not
-- conditioned on the good outcome. All exchanges below are finite sums.
theorem g4b_mask_cross (a b n z o R : Nat) (V : List Bool → List Bool → Nat) :
    g4bMaskMass a b n (fun m => g4bMaskMass z o R (V m)) =
      g4bMaskMass z o R (fun h => g4bMaskMass a b n (fun m => V m h)) := by
  let X := finiteWords [false,true] n
  let Y := finiteWords [false,true] R
  let W := fun m h => wordWeight (tcWeight a b) m*(wordWeight (tcWeight z o) h*V m h)
  unfold g4bMaskMass
  calc
    _ = massSum (fun m => massSum (W m) Y) X := by
      apply massSum_congr
      intro m _
      exact (massSum_scale _ _ _).symm
    _ = massSum (fun h => massSum (fun m => W m h) X) Y := bt_mass_swap W Y X
    _ = _ := by
      apply massSum_congr
      intro h _
      rw [← massSum_scale]
      apply massSum_congr
      intro m _
      dsimp only [W]
      ac_rfl

theorem g4b_layer_hide_swap (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N z o R : Nat) (V : G4BLower → List Nat → List Bool → List Bool → Nat) :
    g4bMaskMass z o R (fun h => g4bLayerMass low W ds Q N (fun l g m => V l g m h)) =
      g4bLayerMass low W ds Q N (fun l g m => g4bMaskMass z o R (V l g m)) := by
  unfold g4bLayerMass
  rw [← g4b_mask_swap z o R low (fun l h => W l*massSum (fun g =>
    g4bMaskMass (Q-1) 1 N (fun m => V l g m h)) (markerWorlds ds))]
  apply massSum_congr
  intro l _
  rw [g4b_mask_scale]
  congr 1
  rw [← g4b_mask_swap z o R (markerWorlds ds) (fun g h => g4bMaskMass (Q-1) 1 N (fun m => V l g m h))]
  apply massSum_congr
  intro g _
  exact g4b_mask_cross z o R (Q-1) 1 N (fun h m => V l g m h)

def g4bTotal (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains) (Q N : Nat) : Nat :=
  massSum W low*(Q^N*markerCount ds)

def g4bBadMass (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N : Nat) (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat) : Nat :=
  g4bLayerMass low W ds Q N (fun l g m => g4bIndicator (g4BadA K Fs s (g4bOutcome l g m)))

def g4bCaptureMass (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N : Nat) (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (w s : Nat) : Nat :=
  g4bMaskMass w 1 ds.length (g4bRestrictedMass low W ds Q N K Fs s)

theorem g4b_capture_lower (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N w s : Nat) (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm))
    (hnorm : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos → ∀ q, q ∈ t.neg → p.1 ≠ q.1)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w) :
    (w^(w*s)*(w+1)^ds.length)*g4bBadMass low W ds Q N K Fs s ≤
      (w+1)^((w+1)*s)*g4bCaptureMass low W ds Q N K Fs w s := by
  let A := fun l g m => g4bIndicator (g4BadA K Fs s (g4bOutcome l g m))
  let B := fun l g m h => g4bIndicator (g4RestrictedA K Fs s (g4bOutcome l g m) h)
  have hpoint : ∀ l, l ∈ low → ∀ g, g ∈ markerWorlds ds → ∀ m, m ∈ finiteWords [false,true] N →
      (w^(w*s)*(w+1)^ds.length)*A l g m ≤ (w+1)^((w+1)*s)*g4bMaskMass w 1 ds.length (B l g m) := by
    intro l _ g hg m _
    let out := g4bOutcome l g m
    have hlen : ∀ x, x ∈ [out] → x.markers.length = ds.length := by
      intro x hx
      rcases List.mem_cons.mp hx with he | ht
      · subst x
        exact g4b_world_length ds g hg
      · exact False.elim (List.not_mem_nil ht)
    have h := g4_concrete_capture_lift [out] (fun _ => 1) K Fs w s ds.length hlen hnorm hw
    simp only [massSum,Nat.add_zero,Nat.one_mul] at h
    rw [← g4b_mask_bool w 1 ds.length (g4RestrictedA K Fs s out)] at h
    exact h
  have h := g4b_layer_mono low W ds Q N _ _ hpoint
  rw [g4b_layer_scale,g4b_layer_scale] at h
  change (w^(w*s)*(w+1)^ds.length)*g4bLayerMass low W ds Q N A ≤
    (w+1)^((w+1)*s)*g4bLayerMass low W ds Q N (fun l g m => g4bMaskMass w 1 ds.length (B l g m)) at h
  rw [← g4b_layer_hide_swap low W ds Q N w 1 ds.length B] at h
  exact h

theorem g4b_capture_upper (N k d w s L den num : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (low : List G4BLower) (W : G4BLower → Nat) (good : G4BLower → RCExternal → Bool)
    (ds : MarkerDomains) (C : List RCAddress) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm))
    (hN : ∀ l, l ∈ low → l.survivors.length = N)
    (hsize : ∀ F, F ∈ Fs → F.length ≤ 2^k)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hcert : ∀ ext l, l ∈ low → good l ext = true → g4bBatchCert d w s C K Fs l ext)
    (hprob : ∀ ext, den*g4bLowerBad low W good ext ≤ num*massSum W low)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length)
    (hM : 0 < markerCount ds) :
    den*L^s*g4bCaptureMass low W ds (4*((k+1+w)*d)) N K Fs w s ≤
      (w+1)^ds.length*((den*(Fs.length*(4*w)^s)+num*L^s)*g4bTotal low W ds (4*((k+1+w)*d)) N) := by
  let Q := 4*((k+1+w)*d)
  let V := g4bRestrictedMass low W ds Q N K Fs s
  let B := (den*(Fs.length*(4*w)^s)+num*L^s)*g4bTotal low W ds Q N
  have hp : ∀ h, h ∈ finiteWords [false,true] ds.length → (den*L^s)*V h ≤ B := by
    intro h _
    simpa only [V,B,Q,g4bTotal,Nat.mul_assoc] using
      g4b_fixed_hide_bound N k d w s L den num hd hm low W good ds C K Fs h hN hsize hw hC hcert hprob hn hL hM
  have hh := g4b_mask_mono w 1 ds.length (fun h => (den*L^s)*V h) (fun _ => B) hp
  rw [g4b_mask_scale,g4b_mask_const] at hh
  exact hh

-- Event B charges the full lower-family failure with all markers visible.
def g4bFullBadMass (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N : Nat) (good : G4BLower → RCExternal → Bool) : Nat :=
  g4bLayerMass low W ds Q N (fun l g _ => g4bIndicator (!(good l (tc2Lookup g))))

theorem g4b_full_failure_bound (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N den num : Nat) (hQ : 1 ≤ Q) (good : G4BLower → RCExternal → Bool)
    (hprob : ∀ ext, den*g4bLowerBad low W good ext ≤ num*massSum W low) :
    den*g4bFullBadMass low W ds Q N good ≤ num*g4bTotal low W ds Q N := by
  let V := fun l g => g4bIndicator (!(good l (tc2Lookup g)))
  have he : g4bFullBadMass low W ds Q N good = Q^N*massSum (fun g => g4bLowerBad low W good (tc2Lookup g)) (markerWorlds ds) := by
    unfold g4bFullBadMass g4bLayerMass
    simp only [g4b_mask_const,Nat.sub_add_cancel hQ]
    calc
      _ = massSum (fun l => W l*(Q^N*massSum (V l) (markerWorlds ds))) low := by
        apply massSum_congr
        intro l _
        rw [massSum_scale]
      _ = Q^N*massSum (fun l => massSum (fun g => W l*V l g) (markerWorlds ds)) low := by
        rw [← massSum_scale]
        apply massSum_congr
        intro l _
        rw [massSum_scale]
        ac_rfl
      _ = _ := by rw [bt_mass_swap (fun l g => W l*V l g) (markerWorlds ds) low] <;> rfl
  have hb := tcMass_mono (fun g => den*g4bLowerBad low W good (tc2Lookup g))
    (fun _ => num*massSum W low) (markerWorlds ds) (fun g _ => hprob (tc2Lookup g))
  rw [massSum_scale,massSum_const,markerWorlds_length] at hb
  rw [he]
  calc
    _ = Q^N*(den*massSum (fun g => g4bLowerBad low W good (tc2Lookup g)) (markerWorlds ds)) := by ac_rfl
    _ ≤ Q^N*(num*massSum W low*markerCount ds) := Nat.mul_le_mul_left _ hb
    _ = _ := by unfold g4bTotal; ac_rfl

/-- Combining capture lower and upper on the SAME measure. All quantities
are integer masses. In normalized notation this is BadA <= (delta' +
H*(4w/L)^s)/kappa^s. The zero-width/zero-L cases remain valid as scaled
inequalities but need positive denominators for probability interpretation. -/
theorem g4b_A_budget (R w s L den J num T bad cap : Nat)
    (hl : (w^(w*s)*(w+1)^R)*bad ≤ (w+1)^((w+1)*s)*cap)
    (hu : den*L^s*cap ≤ (w+1)^R*((den*J+num*L^s)*T)) :
    den*L^s*w^(w*s)*bad ≤ (w+1)^((w+1)*s)*((den*J+num*L^s)*T) := by
  apply cancel_positive_factor ((w+1)^R) _ _ (positive_nat_power (w+1) (by omega) R)
  calc
    _ = (den*L^s)*((w^(w*s)*(w+1)^R)*bad) := by ac_rfl
    _ ≤ (den*L^s)*((w+1)^((w+1)*s)*cap) := Nat.mul_le_mul_left _ hl
    _ = (w+1)^((w+1)*s)*(den*L^s*cap) := by ac_rfl
    _ ≤ (w+1)^((w+1)*s)*((w+1)^R*((den*J+num*L^s)*T)) := Nat.mul_le_mul_left _ hu
    _ = _ := by ac_rfl

def g4bFailureMass (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N : Nat) (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat)
    (good : G4BLower → RCExternal → Bool) : Nat :=
  g4bLayerMass low W ds Q N (fun l g m => g4bIndicator
    (g4BadA K Fs s (g4bOutcome l g m) || !(good l (tc2Lookup g))))

theorem g4b_mask_add (z o n : Nat) (V U : List Bool → Nat) :
    g4bMaskMass z o n (fun m => V m+U m) = g4bMaskMass z o n V+g4bMaskMass z o n U := by
  unfold g4bMaskMass
  simp only [Nat.mul_add,tcMass_add]

theorem g4b_layer_add (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains) (Q N : Nat)
    (V U : G4BLower → List Nat → List Bool → Nat) :
    g4bLayerMass low W ds Q N (fun l g m => V l g m+U l g m) =
      g4bLayerMass low W ds Q N V+g4bLayerMass low W ds Q N U := by
  unfold g4bLayerMass
  simp only [g4b_mask_add,tcMass_add,Nat.mul_add]

theorem g4b_union_failure (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N : Nat) (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm)) (s : Nat)
    (good : G4BLower → RCExternal → Bool) :
    g4bFailureMass low W ds Q N K Fs s good ≤
      g4bBadMass low W ds Q N K Fs s+g4bFullBadMass low W ds Q N good := by
  unfold g4bFailureMass g4bBadMass g4bFullBadMass
  rw [← g4b_layer_add]
  apply g4b_layer_mono
  intro l _ g _ m _
  cases g4BadA K Fs s (g4bOutcome l g m) <;> cases good l (tc2Lookup g) <;> decide

/-- One-layer common A/B probability bound. The sole probabilistic input is
uniform lower-family failure under one finite weighted lower law. This is
exactly the induction premise that G4c must supply for a concrete tower. -/
theorem g4b_one_layer_bound (N k d w s L den num : Nat) (hd : 0 < d) (hm : 2*(s*w) ≤ L)
    (low : List G4BLower) (W : G4BLower → Nat) (good : G4BLower → RCExternal → Bool)
    (ds : MarkerDomains) (C : List RCAddress) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm))
    (hN : ∀ l, l ∈ low → l.survivors.length = N)
    (hsize : ∀ F, F ∈ Fs → F.length ≤ 2^k)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hnorm : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos → ∀ q, q ∈ t.neg → p.1 ≠ q.1)
    (hcert : ∀ ext l, l ∈ low → good l ext = true → g4bBatchCert d w s C K Fs l ext)
    (hprob : ∀ ext, den*g4bLowerBad low W good ext ≤ num*massSum W low)
    (hn : markerND ds) (hL : ∀ r, r < ds.length → L ≤ (markerDomain ds r).length)
    (hM : 0 < markerCount ds) :
    (den*L^s*w^(w*s))*g4bFailureMass low W ds (4*((k+1+w)*d)) N K Fs s good ≤
      ((w+1)^((w+1)*s)*(den*(Fs.length*(4*w)^s)+num*L^s)+L^s*w^(w*s)*num)*
        g4bTotal low W ds (4*((k+1+w)*d)) N := by
  let Q := 4*((k+1+w)*d)
  let Z := g4bTotal low W ds Q N
  let A := g4bBadMass low W ds Q N K Fs s
  let B := g4bFullBadMass low W ds Q N good
  let J := Fs.length*(4*w)^s
  let a := w^(w*s)
  let b := (w+1)^((w+1)*s)
  have ha : den*L^s*a*A ≤ b*((den*J+num*L^s)*Z) :=
    g4b_A_budget ds.length w s L den J num Z A (g4bCaptureMass low W ds Q N K Fs w s)
      (g4b_capture_lower low W ds Q N w s K Fs hnorm hw)
      (g4b_capture_upper N k d w s L den num hd hm low W good ds C K Fs hN hsize hw hC hcert hprob hn hL hM)
  have hb : den*B ≤ num*Z := g4b_full_failure_bound low W ds Q N den num (g4b_Q_positive k d w hd) good hprob
  have hU : g4bFailureMass low W ds Q N K Fs s good ≤ A+B := g4b_union_failure low W ds Q N K Fs s good
  change (den*L^s*a)*g4bFailureMass low W ds Q N K Fs s good ≤
    (b*(den*J+num*L^s)+L^s*a*num)*Z
  calc
    _ ≤ (den*L^s*a)*(A+B) := Nat.mul_le_mul_left _ hU
    _ = den*L^s*a*A+(L^s*a)*(den*B) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ b*((den*J+num*L^s)*Z)+(L^s*a)*(num*Z) := Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)
    _ = (b*(den*J+num*L^s))*Z+(L^s*a*num)*Z := by ac_rfl
    _ = _ := (Nat.add_mul _ _ _).symm

/-- On a nonfailure outcome, the new formula is evaluated by a single
bounded tree on the actual compressed residual cube. -/
theorem g4b_good_truth (N k d w s : Nat) (l : G4BLower) (g : List Nat) (m : List Bool)
    (C : List RCAddress) (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm))
    (good : G4BLower → RCExternal → Bool) (hl : l.survivors.length = N) (hm : m.length = N)
    (hsize : ∀ F, F ∈ Fs → F.length ≤ 2^k)
    (hw : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (hC : ∀ F, F ∈ Fs → ∀ t, t ∈ F → ∀ p, p ∈ t.pos ∨ p ∈ t.neg → p ∈ C)
    (hcert : good l (tc2Lookup g) = true → g4bBatchCert d w s C K Fs l (tc2Lookup g))
    (hgood : (g4BadA K Fs s (g4bOutcome l g m) || !(good l (tc2Lookup g))) = false) :
    ∀ F, F ∈ Fs → ∃ T, g3TreeOK (g4FreeCount (g4bProject l.survivors m)) (s*((k+1+w)*d))
      (fun b => g4Truth g (g3bActive l.val K (g4Embed (g4bProject l.survivors m) b))
        (g3Formula (g3bFormula l.val F) (g4Embed (g4bProject l.survivors m) b))) T := by
  have ha : g4BadA K Fs s (g4bOutcome l g m) = false := by
    cases h : g4BadA K Fs s (g4bOutcome l g m) with
    | false => rfl
    | true => simp only [h,Bool.true_or] at hgood; cases hgood
  have hg : good l (tc2Lookup g) = true := by
    cases h : good l (tc2Lookup g) with
    | true => rfl
    | false => simp only [ha,h,Bool.false_or,Bool.not_false] at hgood; cases hgood
  have hb := hcert hg
  unfold g4bBatchCert at hb
  have hlen := g4b_project_length l.survivors m (hl.trans hm.symm)
  have hbatch : ∀ P, P ∈ g4LowerBatch C ((w+1)*s) (tc2Lookup g) K Fs → ∃ tree,
      g3TreeOK (g4bProject l.survivors m).length d (fun b => g3bEval (l.val b) P) tree := by
    rw [hlen]
    exact hb
  exact g4_good_outcome_truth k d w s C K Fs (g4bOutcome l g m) hsize hw hC hbatch ha

/-- Exact last arithmetic implication for an externally planned rational
budget epsilon = eNum/eDen. The planner's numeric margin must be supplied;
we do not claim an efficient algorithm enumerating the tower. -/
theorem g4b_budget_apply (D C T bad eNum eDen : Nat) (hD : 0 < D)
    (h : D*bad ≤ C*T) (hmargin : eDen*C ≤ eNum*D) : eDen*bad ≤ eNum*T := by
  apply cancel_positive_factor D _ _ hD
  calc
    _ = eDen*(D*bad) := by ac_rfl
    _ ≤ eDen*(C*T) := Nat.mul_le_mul_left _ h
    _ = (eDen*C)*T := by ac_rfl
    _ ≤ (eNum*D)*T := Nat.mul_le_mul_right _ hmargin
    _ = _ := by ac_rfl

/-- The total is not an arbitrary supplied denominator. -/
theorem g4b_layer_total (low : List G4BLower) (W : G4BLower → Nat) (ds : MarkerDomains)
    (Q N : Nat) (hQ : 1 ≤ Q) :
    g4bLayerMass low W ds Q N (fun _ _ _ => 1) = g4bTotal low W ds Q N := by
  unfold g4bLayerMass g4bTotal
  simp only [g4b_mask_total,Nat.sub_add_cancel hQ,massSum_const,markerWorlds_length]
  exact g4b_scale_right W (Q^N*markerCount ds) low

#print axioms g4b_expand_mass
#print axioms g4b_scale_right
#print axioms g4b_double_expand
#print axioms g4b_mix_length
#print axioms g4b_mix_lookup
#print axioms g4b_lookup_none
#print axioms g4b_marker_length
#print axioms g4b_world_length
#print axioms g4b_split_mix
#print axioms g4b_test_lookup
#print axioms g4b_mix_hidden
#print axioms g4b_action_congr
#print axioms g4b_ask_hidden
#print axioms g4b_scan_congr
#print axioms g4b_rcWorld_congr
#print axioms g4b_reach_congr
#print axioms g4b_pad_congr
#print axioms g4b_pad_is_mixed
#print axioms g4b_head_mass
#print axioms g4b_mix_mass
#print axioms g4b_conditional_marker_mass
#print axioms g4b_counts
#print axioms g4b_project_length
#print axioms g4b_mask_step
#print axioms g4b_mask_bool
#print axioms g4b_mask_total
#print axioms g4b_project_mass
#print axioms g4b_project_bool_mass
#print axioms g4b_mask_congr
#print axioms g4b_mask_mono
#print axioms g4b_mask_scale
#print axioms g4b_mask_swap
#print axioms g4b_mask_const
#print axioms g4b_indicator_le
#print axioms g4b_any_indicator_le
#print axioms g4b_projected_marker_mass
#print axioms g4b_padded_bound
#print axioms g4b_Q_positive
#print axioms g4b_padded_projected_bound
#print axioms g4b_marker_positive
#print axioms g4b_layer_scale
#print axioms g4b_layer_mono
#print axioms g4b_padded_total_bound
#print axioms g4b_fixed_exterior_bound
#print axioms g4b_layer_resampling
#print axioms g4b_fixed_hide_bound
#print axioms g4b_mask_cross
#print axioms g4b_layer_hide_swap
#print axioms g4b_capture_lower
#print axioms g4b_capture_upper
#print axioms g4b_full_failure_bound
#print axioms g4b_A_budget
#print axioms g4b_mask_add
#print axioms g4b_layer_add
#print axioms g4b_union_failure
#print axioms g4b_one_layer_bound
#print axioms g4b_good_truth
#print axioms g4b_budget_apply
#print axioms g4b_layer_total

end GlobalSingletonEncoding


/-! G4c1: executable finite certificate flags, unconditional layer law,
and the G1 base adapter. A law is a finite list of atoms; repetitions encode
integer multiplicity. In particular function-valued valuations need no
DecidableEq, and bad atoms are never removed. This is a finite mathematical
enumerator, not a resource-efficient oracle simulator. -/
namespace GlobalSingletonEncoding

def g4cFlat {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x::xs => f x ++ g4cFlat f xs

theorem g4c_flat_mem {α β : Type} (f : α → List β) (y : β) : ∀ xs,
    y ∈ g4cFlat f xs ↔ ∃ x, x ∈ xs ∧ y ∈ f x
  | [] => by
    constructor
    · intro h; cases h
    · rintro ⟨x,hx,_⟩; cases hx
  | x::xs => by
    change y ∈ f x ++ g4cFlat f xs ↔ _
    rw [List.mem_append,g4c_flat_mem f y xs]
    constructor
    · rintro (h | ⟨z,hz,hy⟩)
      · exact ⟨x,List.Mem.head xs,h⟩
      · exact ⟨z,List.mem_cons_of_mem x hz,hy⟩
    · rintro ⟨z,hz,hy⟩
      rcases List.mem_cons.mp hz with he | ht
      · subst z; exact Or.inl hy
      · exact Or.inr ⟨z,ht,hy⟩

theorem g4c_flat_mass {α β : Type} (f : α → List β) (W : β → Nat) : ∀ xs,
    massSum W (g4cFlat f xs) = massSum (fun x => massSum W (f x)) xs
  | [] => rfl
  | x::xs => by simp only [g4cFlat,massSum_append,g4c_flat_mass f W xs,massSum]

def g4cRepeat {α : Type} (x : α) : Nat → List α
  | 0 => []
  | n+1 => x::g4cRepeat x n

theorem g4c_repeat_mem {α : Type} (x y : α) : ∀ n,
    y ∈ g4cRepeat x n → y = x
  | 0,h => False.elim (List.not_mem_nil h)
  | n+1,h => by
    rcases List.mem_cons.mp h with he | ht
    · exact he
    · exact g4c_repeat_mem x y n ht

theorem g4c_repeat_mass {α : Type} (x : α) (W : α → Nat) : ∀ n,
    massSum W (g4cRepeat x n) = n*W x
  | 0 => by simp only [g4cRepeat,massSum,Nat.zero_mul]
  | n+1 => by simp only [g4cRepeat,massSum,g4c_repeat_mass x W n,Nat.succ_mul,Nat.add_comm]

def g4cPush {α β : Type} (W : α → Nat) (f : α → β) (xs : List α) : List β :=
  g4cFlat (fun x => g4cRepeat (f x) (W x)) xs

theorem g4c_push_mass {α β : Type} (W : α → Nat) (f : α → β) (xs : List α) (V : β → Nat) :
    massSum V (g4cPush W f xs) = massSum (fun x => W x * V (f x)) xs := by
  unfold g4cPush
  rw [g4c_flat_mass]
  apply massSum_congr
  intro x _
  exact g4c_repeat_mass (f x) V (W x)

theorem g4c_push_member {α β : Type} (W : α → Nat) (f : α → β) (xs : List α) (y : β)
    (hy : y ∈ g4cPush W f xs) : ∃ x, x ∈ xs ∧ y = f x := by
  obtain ⟨x,hx,h⟩ := (g4c_flat_mem (fun x => g4cRepeat (f x) (W x)) y xs).mp hy
  exact ⟨x,hx,g4c_repeat_mem (f x) y (W x) h⟩

/-! Exact decision procedure for existence of a bounded truth tree.
The full finite pool is chosen from n,d alone. An invalid query rejects;
it is equivalent on the length-n cube to a false leaf. -/
def g4cNodes (n : Nat) (ts : List BTTree) : List BTTree :=
  g4cFlat (fun i => g4cFlat (fun l => ts.map (fun r => BTTree.query i l r)) ts) (digitAlphabet n)

def g4cPool (n : Nat) : Nat → List BTTree
  | 0 => [.leaf false,.leaf true]
  | d+1 => [.leaf false,.leaf true] ++ g4cNodes n (g4cPool n d)

theorem g4c_nodes_member (n : Nat) (ts : List BTTree) (T : BTTree) :
    T ∈ g4cNodes n ts ↔ ∃ i l r, i < n ∧ l ∈ ts ∧ r ∈ ts ∧ T = .query i l r := by
  unfold g4cNodes
  constructor
  · intro h
    obtain ⟨i,hi,hT⟩ := (g4c_flat_mem _ T _).mp h
    obtain ⟨l,hl,hR⟩ := (g4c_flat_mem _ T _).mp hT
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hR
    exact ⟨i,l,r,(digitAlphabet_mem n i).mp hi,hl,hr,he.symm⟩
  · rintro ⟨i,l,r,hi,hl,hr,rfl⟩
    apply (g4c_flat_mem _ _ _).mpr
    refine ⟨i,(digitAlphabet_mem n i).mpr hi,?_⟩
    apply (g4c_flat_mem _ _ _).mpr
    exact ⟨l,hl,List.mem_map.mpr ⟨r,hr,rfl⟩⟩

theorem g4c_pool_leaf (n d : Nat) (b : Bool) : BTTree.leaf b ∈ g4cPool n d := by
  cases d with
  | zero => cases b <;> simp [g4cPool]
  | succ d =>
    apply List.mem_append.mpr
    apply Or.inl
    cases b <;> simp

theorem g4c_pool_depth (n : Nat) : ∀ d T, T ∈ g4cPool n d → btDepth T ≤ d
  | 0,T,h => by
    change T ∈ [BTTree.leaf false,BTTree.leaf true] at h
    rcases List.mem_cons.mp h with he | ht
    · subst T; exact Nat.le_refl _
    · rcases List.mem_cons.mp ht with he | hf
      · subst T; exact Nat.le_refl _
      · exact False.elim (List.not_mem_nil hf)
  | d+1,T,h => by
    change T ∈ [BTTree.leaf false,BTTree.leaf true] ++ g4cNodes n (g4cPool n d) at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with he | ht
      · subst T; exact Nat.zero_le _
      · rcases List.mem_cons.mp ht with he | hf
        · subst T; exact Nat.zero_le _
        · exact False.elim (List.not_mem_nil hf)
    · obtain ⟨i,l,r,_,hl,hr,rfl⟩ := (g4c_nodes_member n _ T).mp h
      have h1 := g4c_pool_depth n d l hl
      have h2 := g4c_pool_depth n d r hr
      have hh : max (btDepth l) (btDepth r) ≤ d := by
        by_cases he : btDepth l ≤ btDepth r
        · rw [Nat.max_eq_right he]; exact h2
        · rw [Nat.max_eq_left (by omega)]; exact h1
      simp only [btDepth]; omega

/-- Every bounded tree has an equivalent representative in the pool.
Completeness allows repeated and invalid reads, as in the existing g3TreeOK. -/
theorem g4c_pool_complete (n : Nat) : ∀ d T, btDepth T ≤ d →
    ∃ U, U ∈ g4cPool n d ∧ ∀ b, b.length = n → btEval U b = btEval T b
  | 0,.leaf b,_ => ⟨.leaf b,g4c_pool_leaf n 0 b,fun _ _ => rfl⟩
  | 0,.query i lo hi,h => by
    have hh : Nat.succ (max (btDepth lo) (btDepth hi)) ≤ 0 := by
      simpa only [btDepth, Nat.add_comm 1] using h
    exact False.elim (Nat.not_succ_le_zero _ hh)
  | d+1,.leaf b,_ => ⟨.leaf b,g4c_pool_leaf n (d+1) b,fun _ _ => rfl⟩
  | d+1,.query i lo hi,h => by
    by_cases hr : i < n
    · have hmax : max (btDepth lo) (btDepth hi) ≤ d := by simp only [btDepth] at h; omega
      obtain ⟨l,hl,hel⟩ := g4c_pool_complete n d lo (Nat.le_trans (Nat.le_max_left _ _) hmax)
      obtain ⟨r,hh,her⟩ := g4c_pool_complete n d hi (Nat.le_trans (Nat.le_max_right _ _) hmax)
      refine ⟨.query i l r,?_,?_⟩
      · exact List.mem_append.mpr (Or.inr ((g4c_nodes_member n _ _).mpr ⟨i,l,r,hr,hl,hh,rfl⟩))
      · intro b hb
        cases he : btRead i b with
        | none => simp only [btEval,he]
        | some v => cases v <;> simp only [btEval,he,hel b hb,her b hb]
    · refine ⟨.leaf false,g4c_pool_leaf n (d+1) false,?_⟩
      intro b hb
      have he := g3_read_out_of_range b i (by omega)
      simp only [btEval,he]

theorem g4c_cube_member (n : Nat) (b : List Bool) : b ∈ finiteWords [false,true] n ↔ b.length = n := by
  rw [finiteWords_mem]
  exact ⟨fun h => h.1,fun h => ⟨h,fun x _ => by cases x <;> simp⟩⟩

def g4cTreeChecks (n : Nat) (P : List Bool → Bool) (T : BTTree) : Bool :=
  (finiteWords [false,true] n).all (fun b => decide (btEval T b = P b))

def g4cHasTree (n d : Nat) (P : List Bool → Bool) : Bool := (g4cPool n d).any (g4cTreeChecks n P)

theorem g4c_has_tree_iff (n d : Nat) (P : List Bool → Bool) :
    g4cHasTree n d P = true ↔ ∃ T, g3TreeOK n d P T := by
  unfold g4cHasTree
  rw [List.any_eq_true]
  constructor
  · rintro ⟨T,ht,hc⟩
    refine ⟨T,g4c_pool_depth n d T ht,?_⟩
    intro b hb
    exact of_decide_eq_true ((tc2_all_spec _ _).mp hc b ((g4c_cube_member n b).mpr hb))
  · rintro ⟨T,hd,he⟩
    obtain ⟨U,hu,hU⟩ := g4c_pool_complete n d T hd
    refine ⟨U,hu,?_⟩
    apply (tc2_all_spec _ _).mpr
    intro b hb
    have hl := (g4c_cube_member n b).mp hb
    exact decide_eq_true ((hU b hl).trans (he b hl))

def g4cGood (l : G4BLower) (d : Nat) (Fs : List G3BDNF) : Bool :=
  Fs.all (fun F => g4cHasTree (g4FreeCount l.survivors) d (fun b => g3bEval (l.val b) F))

theorem g4c_good_iff (l : G4BLower) (d : Nat) (Fs : List G3BDNF) :
    g4cGood l d Fs = true ↔ ∀ F, F ∈ Fs → ∃ T,
      g3TreeOK (g4FreeCount l.survivors) d (fun b => g3bEval (l.val b) F) T := by
  unfold g4cGood
  rw [tc2_all_spec]
  exact ⟨fun h F hf => (g4c_has_tree_iff _ _ _).mp (h F hf),
    fun h F hf => (g4c_has_tree_iff _ _ _).mpr (h F hf)⟩

def g4cBadMass (law : List G4BLower) (d : Nat) (Fs : List G3BDNF) : Nat :=
  massSum (fun l => g4bIndicator (!(g4cGood l d Fs))) law

/-- Universal per-family guarantee; not a simultaneous guarantee over all
families. This property describes the lower distribution, not a flag given
separately for each realization. -/
def g4cUniform (law : List G4BLower) (H w d den num : Nat) : Prop :=
  ∀ Fs : List G3BDNF, Fs.length ≤ H → (∀ F, F ∈ Fs → g3bWidth F w) →
    den*g4cBadMass law d Fs ≤ num*law.length

def g4cBatchGood (d w s : Nat) (C : List RCAddress) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (l : G4BLower) (ext : RCExternal) : Bool :=
  g4cGood l d (g4LowerBatch C ((w+1)*s) ext K Fs)

theorem g4c_batch_certificate (d w s : Nat) (C : List RCAddress) (K : Nat → G3BDNF)
    (Fs : List (List G3BSymbolicTerm)) (l : G4BLower) (ext : RCExternal)
    (h : g4cBatchGood d w s C K Fs l ext = true) : g4bBatchCert d w s C K Fs l ext :=
  (g4c_good_iff l d _).mp h

theorem g4c_batch_probability (low : List G4BLower) (d w s B M H T den num H' : Nat)
    (C : List RCAddress) (K : Nat → G3BDNF) (Fs : List (List G3BSymbolicTerm))
    (hIH : g4cUniform low H' (w*T) d den num)
    (hH' : g4LowerBudget B M w s H ≤ H') (hB : C.length ≤ B) (hH : Fs.length ≤ H)
    (hM : ∀ F, F ∈ Fs → F.length ≤ M) (hT : 1 ≤ T) (hw : 1 ≤ w)
    (hK : ∀ r, g3bWidth (K r) T)
    (hF : ∀ F, F ∈ Fs → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ w)
    (ext : RCExternal) :
    den*g4bLowerBad low (fun _ => 1) (g4cBatchGood d w s C K Fs) ext ≤ num*massSum (fun _ => 1) low := by
  have hlen := Nat.le_trans (g4_batch_budget C ext K Fs B M w s H hB hH hM) hH'
  have hwidth := g4_batch_width C ((w+1)*s) ext K Fs T w hT hw hK hF
  have h := hIH (g4LowerBatch C ((w+1)*s) ext K Fs) hlen hwidth
  simpa only [g4bLowerBad,g4cBadMass,g4cBatchGood,Nat.one_mul,massSum_const] using h

/-! Original-coordinate successor state. The actual oracle-bit valuation
is evaluated on the compressed cube, not on a fresh independent cube. -/
def g4cSurvive : List Bool → List Bool → List Bool
  | x::xs,y::ys => (x && y)::g4cSurvive xs ys
  | _,_ => []

theorem g4c_survive_length : ∀ S m : List Bool, S.length = m.length → (g4cSurvive S m).length = S.length
  | [],_,_ => rfl
  | _::_,[],h => by cases h
  | x::xs,y::ys,h => by simp only [g4cSurvive,List.length_cons,g4c_survive_length xs ys (Nat.succ.inj h)]

theorem g4c_survive_count : ∀ S m : List Bool,
    g4FreeCount (g4cSurvive S m) = g4FreeCount (g4bProject S m)
  | [],m => by cases m <;> rfl
  | x::xs,[] => by cases x <;> rfl
  | x::xs,y::ys => by cases x <;> cases y <;>
      simp only [g4cSurvive,g4bProject,g4FreeCount,Bool.false_and,Bool.true_and,g4c_survive_count xs ys]

def g4cStep (addr : Nat → Option RCAddress) (K : Nat → G3BDNF)
    (l : G4BLower) (g : List Nat) (m : List Bool) : G4BLower :=
  ⟨g4cSurvive l.survivors m,fun b i =>
    let old := g4Embed (g4bProject l.survivors m) b
    match addr i with
    | none => l.val old i
    | some p => tc2Actual g (g3bActive l.val K old) p⟩

def g4cExtend (N Q : Nat) (ds : MarkerDomains) (addr : Nat → Option RCAddress)
    (K : Nat → G3BDNF) (law : List G4BLower) : List G4BLower :=
  g4cFlat (fun l => g4cFlat (fun g =>
    g4cPush (wordWeight (tcWeight (Q-1) 1)) (g4cStep addr K l g) (finiteWords [false,true] N))
      (markerWorlds ds)) law

theorem g4c_extend_mass (N Q : Nat) (ds : MarkerDomains) (addr : Nat → Option RCAddress)
    (K : Nat → G3BDNF) (law : List G4BLower) (V : G4BLower → Nat) :
    massSum V (g4cExtend N Q ds addr K law) = g4bLayerMass law (fun _ => 1) ds Q N
      (fun l g m => V (g4cStep addr K l g m)) := by
  unfold g4cExtend g4bLayerMass
  rw [g4c_flat_mass]
  apply massSum_congr
  intro l _
  rw [Nat.one_mul,g4c_flat_mass]
  apply massSum_congr
  intro g _
  exact g4c_push_mass _ _ _ V

theorem g4c_extend_total (N Q : Nat) (ds : MarkerDomains) (addr : Nat → Option RCAddress)
    (K : Nat → G3BDNF) (law : List G4BLower) (hQ : 1 ≤ Q) :
    (g4cExtend N Q ds addr K law).length = law.length*(Q^N*markerCount ds) := by
  have h := g4c_extend_mass N Q ds addr K law (fun _ => 1)
  rw [g4b_layer_total law (fun _ => 1) ds Q N hQ] at h
  simpa only [g4bTotal,massSum_const,Nat.one_mul] using h

theorem g4c_extend_member (N Q : Nat) (ds : MarkerDomains) (addr : Nat → Option RCAddress)
    (K : Nat → G3BDNF) (law : List G4BLower) (x : G4BLower)
    (hx : x ∈ g4cExtend N Q ds addr K law) :
    ∃ l, l ∈ law ∧ ∃ g, g ∈ markerWorlds ds ∧ ∃ m, m ∈ finiteWords [false,true] N ∧ x = g4cStep addr K l g m := by
  obtain ⟨l,hl,h⟩ := (g4c_flat_mem _ x _).mp hx
  obtain ⟨g,hg,hm⟩ := (g4c_flat_mem _ x _).mp h
  obtain ⟨m,hmem,he⟩ := g4c_push_member _ _ _ _ hm
  exact ⟨l,hl,g,hg,m,hmem,he⟩

theorem g4c_extend_original (N Q : Nat) (ds : MarkerDomains) (addr : Nat → Option RCAddress)
    (K : Nat → G3BDNF) (law : List G4BLower)
    (hN : ∀ l, l ∈ law → l.survivors.length = N) :
    ∀ x, x ∈ g4cExtend N Q ds addr K law → x.survivors.length = N := by
  intro x hx
  obtain ⟨l,hl,g,_,m,hm,rfl⟩ := g4c_extend_member N Q ds addr K law x hx
  exact (g4c_survive_length l.survivors m ((hN l hl).trans ((g4c_cube_member N m).mp hm).symm)).trans (hN l hl)

/-! Base adapter: the G1 word stores rows in descending row order. The
survivor mask uses that same list order; natural row index i maps to n-1-i.
No row absent from the source universe is introduced by the adapter. -/
def g4cFreeRow : RowState → Bool
  | .S _ => true
  | _ => false

def g4cResolve (xs : List RowState) (b : List Bool) (i : Nat) : RowState :=
  match realizeRows xs i with
  | .S j => if btRead (xs.length-1-i) b = some true then .E else .U j
  | .U j => .U j
  | .E => .E

theorem g4c_resolve_refines (xs : List RowState) (b : List Bool) :
    RefinesAll (realizeRows xs) (g4cResolve xs b) := by
  intro i
  cases h : realizeRows xs i with
  | E => simp only [g4cResolve,h]; exact .same _
  | U j => simp only [g4cResolve,h]; exact .same _
  | S j =>
    by_cases hb : btRead (xs.length-1-i) b = some true
    · simp only [g4cResolve,h,ite_eq_left hb]; exact .erase j
    · simp only [g4cResolve,h,ite_eq_right hb]; exact .fix j

theorem g4c_resolve_fixed (xs : List RowState) (b : List Bool) : FullyFixed (g4cResolve xs b) := by
  intro i j
  cases h : realizeRows xs i with
  | E => simp [g4cResolve,h]
  | U a => simp [g4cResolve,h]
  | S a => by_cases hb : btRead (xs.length-1-i) b = some true <;> simp [g4cResolve,h,hb]

def g4cCDTTree (xs : List RowState) : CDT → BTTree
  | .leaf b => .leaf b
  | .exhausted => .leaf false
  | .query i lo hi =>
    match realizeRows xs i with
    | .E => g4cCDTTree xs hi
    | .U _ => g4cCDTTree xs lo
    | .S _ => .query (xs.length-1-i) (g4cCDTTree xs lo) (g4cCDTTree xs hi)

theorem g4c_cdt_depth (xs : List RowState) : ∀ T,
    btDepth (g4cCDTTree xs T) ≤ cdtDepth T
  | .leaf _ => Nat.le_refl _
  | .exhausted => Nat.le_refl _
  | .query i lo hi => by
    have hl := g4c_cdt_depth xs lo
    have hh := g4c_cdt_depth xs hi
    have h1 := Nat.le_max_left (cdtDepth lo) (cdtDepth hi)
    have h2 := Nat.le_max_right (cdtDepth lo) (cdtDepth hi)
    cases hr : realizeRows xs i with
    | E => simp only [g4cCDTTree,hr,cdtDepth]; omega
    | U j => simp only [g4cCDTTree,hr,cdtDepth]; omega
    | S j =>
      have hm : max (btDepth (g4cCDTTree xs lo)) (btDepth (g4cCDTTree xs hi)) ≤ max (cdtDepth lo) (cdtDepth hi) :=
        by
          by_cases he : btDepth (g4cCDTTree xs lo) ≤ btDepth (g4cCDTTree xs hi)
          · rw [Nat.max_eq_right he]; exact Nat.le_trans hh h2
          · rw [Nat.max_eq_left (by omega)]; exact Nat.le_trans hl h1
      simp only [g4cCDTTree,hr,btDepth,cdtDepth]; omega

theorem g4c_cdt_eval (xs : List RowState) (b : List Bool) (hb : b.length = xs.length) : ∀ T,
    CDTComplete T → some (btEval (g4cCDTTree xs T) b) = evalCDT (g4cResolve xs b) T
  | .leaf _,_ => rfl
  | .exhausted,h => False.elim h
  | .query i lo hi,h => by
    have hl := g4c_cdt_eval xs b hb lo h.1
    have hh := g4c_cdt_eval xs b hb hi h.2
    cases hr : realizeRows xs i with
    | E => simpa only [g4cCDTTree,hr,evalCDT,g4cResolve,isEmptyRow,reduceIte] using hh
    | U j => simpa only [g4cCDTTree,hr,evalCDT,g4cResolve,isEmptyRow,Bool.false_eq_true,reduceIte] using hl
    | S j =>
      have hi' : i < xs.length := by
        by_cases h : i < xs.length
        · exact h
        · have he := realizeRows_tail xs i (by omega)
          rw [hr] at he; cases he
      obtain ⟨v,hv⟩ := g3_read_in_range b (xs.length-1-i) (by omega)
      cases v with
      | false => simpa [g4cCDTTree,hr,btEval,hv,evalCDT,g4cResolve,isEmptyRow] using hl
      | true => simpa [g4cCDTTree,hr,btEval,hv,evalCDT,g4cResolve,isEmptyRow] using hh

def g4cBaseVal (decode : Nat → RCAddress) (xs : List RowState) (b : List Bool) (i : Nat) : Bool :=
  match g4cResolve xs (g4Embed (xs.map g4cFreeRow) b) (decode i).1 with
  | .U j => decide (j = (decode i).2)
  | _ => false

def g4cBaseState (decode : Nat → RCAddress) (xs : List RowState) : G4BLower :=
  ⟨xs.map g4cFreeRow,g4cBaseVal decode xs⟩

def g4cBaseDNF (decode : Nat → RCAddress) (F : G3BDNF) : DNF :=
  F.map (fun t => t.map (fun p => ⟨(decode p.1).1,(decode p.1).2,p.2⟩))

theorem g4c_base_conj (decode : Nat → RCAddress) (xs : List RowState) (b : List Bool) : ∀ t : G3BConj,
    g3bConj (g4cBaseVal decode xs b) t = satisfied (g4cResolve xs (g4Embed (xs.map g4cFreeRow) b))
      (t.map (fun p => ⟨(decode p.1).1,(decode p.1).2,p.2⟩))
  | [] => rfl
  | p::ps => by
    let z := g4cResolve xs (g4Embed (xs.map g4cFreeRow) b)
    let l : Literal := ⟨(decode p.1).1,(decode p.1).2,p.2⟩
    have hv : g3bLit (g4cBaseVal decode xs b) p = decide (litValue (z l.row) l = some true) := by
      change decide (g4cBaseVal decode xs b p.1 = p.2) = decide (litValue (z (decode p.1).1) l = some true)
      cases h : z (decode p.1).1 with
      | E =>
        have he : g4cBaseVal decode xs b p.1 = false := by
          unfold g4cBaseVal; change (match z (decode p.1).1 with | .U j => decide (j = (decode p.1).2) | _ => false) = false
          rw [h]
        rw [he]
        cases hs : p.2 <;> simp [l,litValue,hs]
      | U j =>
        have he : g4cBaseVal decode xs b p.1 = decide (j = (decode p.1).2) := by
          unfold g4cBaseVal; change (match z (decode p.1).1 with | .U k => decide (k = (decode p.1).2) | _ => false) = decide (j = (decode p.1).2)
          rw [h]
        rw [he]
        by_cases ha : j = (decode p.1).2 <;> cases hs : p.2 <;> simp [l,litValue,ha,hs]
      | S j => exact False.elim (g4c_resolve_fixed xs _ (decode p.1).1 j h)
    change (g3bLit (g4cBaseVal decode xs b) p && g3bConj (g4cBaseVal decode xs b) ps) =
      (if litValue (z l.row) l = some true then satisfied z (ps.map (fun p => ⟨(decode p.1).1,(decode p.1).2,p.2⟩)) else false)
    rw [hv,g4c_base_conj decode xs b ps]
    by_cases h : litValue (z l.row) l = some true <;> simp [h,z]

theorem g4c_base_eval (decode : Nat → RCAddress) (xs : List RowState) (b : List Bool) : ∀ F,
    g3bEval (g4cBaseVal decode xs b) F = evalDNF (g4cResolve xs (g4Embed (xs.map g4cFreeRow) b)) (g4cBaseDNF decode F)
  | [] => rfl
  | t::ts => by
    change (g3bConj (g4cBaseVal decode xs b) t || g3bEval (g4cBaseVal decode xs b) ts) = _
    rw [g4c_base_conj decode xs b t,g4c_base_eval decode xs b ts] <;> rfl

theorem g4c_base_width (decode : Nat → RCAddress) (F : G3BDNF) (w : Nat) (h : g3bWidth F w) :
    WidthBound (g4cBaseDNF decode F) w := by
  intro t ht
  obtain ⟨u,hu,he⟩ := List.mem_map.mp ht
  subst t
  simpa only [List.length_map] using h u hu

theorem g4c_base_tree (decode : Nat → RCAddress) (xs : List RowState) (F : G3BDNF) (d : Nat)
    (hn : Normalized (g4cBaseDNF decode F))
    (hd : cdtDepth (canonicalCDT (g4cBaseDNF decode F) (realizeRows xs)) ≤ d) :
    ∃ T, g3TreeOK (g4FreeCount (g4cBaseState decode xs).survivors) d
      (fun b => g3bEval ((g4cBaseState decode xs).val b) F) T := by
  let mask := xs.map g4cFreeRow
  let U := canonicalCDT (g4cBaseDNF decode F) (realizeRows xs)
  let T := g4cCDTTree xs U
  refine ⟨g4RestrictTree mask T, Nat.le_trans (g4_restrict_depth mask T) (Nat.le_trans (g4c_cdt_depth xs U) hd),?_⟩
  intro b hb
  have hb' : b.length = g4FreeCount mask := hb
  have hl : (g4Embed mask b).length = xs.length := by rw [g4_embed_length]; exact List.length_map _
  rw [g4_restrict_eval mask b hb' T]
  have he := g4c_cdt_eval xs (g4Embed mask b) hl U (canonical_complete _ _ hn)
  have hf := canonical_semantics (g4cBaseDNF decode F) (realizeRows xs) (g4cResolve xs (g4Embed mask b)) hn
    (g4c_resolve_refines xs _) (g4c_resolve_fixed xs _)
  have h := Option.some.inj (he.trans hf)
  exact h.trans (g4c_base_eval decode xs b F).symm

def g4cBaseLaw (a q L N : Nat) (decode : Nat → RCAddress) : List G4BLower :=
  g4cPush (wordWeight (rowP a q L)) (g4cBaseState decode) (finiteWords (pAlphabet L) N)

theorem g4c_base_total (a q L N : Nat) (ha : a ≤ q) (decode : Nat → RCAddress) :
    (g4cBaseLaw a q L N decode).length = (rowDenominator q L)^N := by
  have h := g4c_push_mass (wordWeight (rowP a q L)) (g4cBaseState decode) (finiteWords (pAlphabet L) N) (fun _ => 1)
  simpa only [g4cBaseLaw,massSum_const,Nat.one_mul,Nat.mul_one,pUniverse_normalized a q L N ha] using h

theorem g4c_base_original (a q L N : Nat) (decode : Nat → RCAddress) :
    ∀ l, l ∈ g4cBaseLaw a q L N decode → l.survivors.length = N := by
  intro l hl
  obtain ⟨xs,hxs,rfl⟩ := g4c_push_member _ _ _ l hl
  change (xs.map g4cFreeRow).length = N
  rw [List.length_map]
  exact ((finiteWords_mem (pAlphabet L) N xs).mp hxs).1

/-- Single-formula base failure is bounded by the *actual* G1 bad mass.
The inequality is in the correct direction: the exhaustive certificate
search could find a shorter tree than the canonical one. -/
theorem g4c_base_bad_le (a q L N d : Nat) (decode : Nat → RCAddress) (F : G3BDNF)
    (hn : Normalized (g4cBaseDNF decode F)) :
    g4cBadMass (g4cBaseLaw a q L N decode) d [F] ≤ badMass (g4cBaseDNF decode F) a q L N (d+1) := by
  unfold g4cBadMass g4cBaseLaw badMass
  rw [g4c_push_mass]
  apply tcMass_mono
  intro xs _
  by_cases hd : cdtDepth (canonicalCDT (g4cBaseDNF decode F) (realizeRows xs)) ≤ d
  · have hc := g4c_base_tree decode xs F d hn hd
    have hg : g4cGood (g4cBaseState decode xs) d [F] = true := by
      apply (g4c_good_iff _ _ _).mpr
      intro G hG
      rcases List.mem_cons.mp hG with he | he
      · subst G; exact hc
      · exact False.elim (List.not_mem_nil he)
    have hn' : ¬ d+1 ≤ cdtDepth (canonicalCDT (g4cBaseDNF decode F) (realizeRows xs)) := by omega
    simp only [hg,Bool.not_true,g4bIndicator,Bool.false_eq_true,reduceIte,Nat.mul_zero,badWeight,ite_eq_right hn',Nat.le_refl]
  · have hh : d+1 ≤ cdtDepth (canonicalCDT (g4cBaseDNF decode F) (realizeRows xs)) := by omega
    rw [badWeight,ite_eq_left hh]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (wordWeight (rowP a q L) xs) (g4b_indicator_le (!(g4cGood (g4cBaseState decode xs) d [F])))

/-! Base normalization and a family-wide G1 budget. The lower induction
may supply arbitrary signed DNFs, including duplicate and contradictory
literals, so normalization is derived rather than assumed. -/
def g4cNub {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs => if x ∈ xs then g4cNub xs else x::g4cNub xs

theorem g4c_nub_mem {α : Type} [DecidableEq α] (y : α) : ∀ xs,
    y ∈ g4cNub xs ↔ y ∈ xs
  | [] => by rfl
  | x::xs => by
    by_cases hx : x ∈ xs
    · rw [g4cNub,ite_eq_left hx,g4c_nub_mem y xs,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun he => he.symm ▸ hx) id⟩
    · rw [g4cNub,ite_eq_right hx,List.mem_cons,List.mem_cons,g4c_nub_mem y xs]

theorem g4c_nub_length {α : Type} [DecidableEq α] : ∀ xs : List α,
    (g4cNub xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | x::xs => by
    have h := g4c_nub_length xs
    by_cases hx : x ∈ xs
    · simp only [g4cNub,ite_eq_left hx,List.length_cons]; omega
    · simp only [g4cNub,ite_eq_right hx,List.length_cons]; omega

theorem g4c_nub_nodup {α : Type} [DecidableEq α] : ∀ xs : List α, (g4cNub xs).Nodup
  | [] => List.nodup_nil
  | x::xs => by
    by_cases hx : x ∈ xs
    · simpa only [g4cNub,ite_eq_left hx] using g4c_nub_nodup xs
    · simp only [g4cNub,ite_eq_right hx,List.nodup_cons]
      exact ⟨fun h => hx ((g4c_nub_mem x xs).mp h),g4c_nub_nodup xs⟩

def g4cNoOpp (t : Term) : Bool := t.all (fun l => t.all (fun k =>
  decide (l.row = k.row → l.addr = k.addr → l.positive = k.positive)))

theorem g4c_noopp_iff (t : Term) : g4cNoOpp t = true ↔ NoOpposite t := by
  constructor
  · intro h l k hl hk hr ha
    have hh := (tc2_all_spec _ _).mp h l hl
    exact (of_decide_eq_true ((tc2_all_spec _ _).mp hh k hk)) hr ha
  · intro h
    apply (tc2_all_spec _ _).mpr
    intro l hl
    apply (tc2_all_spec _ _).mpr
    intro k hk
    exact decide_eq_true (h l k hl hk)

theorem g4c_satisfied_spec (z : Assignment) : ∀ t,
    satisfied z t = true ↔ ∀ l, l ∈ t → litValue (z l.row) l = some true
  | [] => by
    constructor
    · intro _ l hl; cases hl
    · intro _; rfl
  | l::ls => by
    constructor
    · intro h k hk
      by_cases he : litValue (z l.row) l = some true
      · have ht : satisfied z ls = true := by simpa only [satisfied,ite_eq_left he] using h
        rcases List.mem_cons.mp hk with eq | hm
        · subst k; exact he
        · exact (g4c_satisfied_spec z ls).mp ht k hm
      · simp only [satisfied,ite_eq_right he] at h; cases h
    · exact satisfied_of_all z (l::ls)

theorem g4c_satisfied_noopp (z : Assignment) (t : Term) (h : satisfied z t = true) : NoOpposite t := by
  intro l k hl hk hr ha
  have h1 := (g4c_satisfied_spec z t).mp h l hl
  have h2 := (g4c_satisfied_spec z t).mp h k hk
  rw [← hr] at h2
  cases hs : z l.row with
  | E =>
    cases hL : l.positive <;> cases hK : k.positive <;> simp [litValue,hs,hL,hK] at h1 h2 ⊢
  | U j =>
    by_cases hj : j = l.addr
    · cases hL : l.positive <;> cases hK : k.positive <;> simp [litValue,hs,hj,← ha,hL,hK] at h1 h2 ⊢
    · have hk' : j ≠ k.addr := fun he => hj (he.trans ha.symm)
      cases hL : l.positive <;> cases hK : k.positive <;> simp [litValue,hs,hj,hk',hL,hK] at h1 h2 ⊢
  | S j =>
    by_cases hj : j = l.addr
    · simp [litValue,hs,hj] at h1
    · have hk' : j ≠ k.addr := fun he => hj (he.trans ha.symm)
      cases hL : l.positive <;> cases hK : k.positive <;> simp [litValue,hs,hj,hk',hL,hK] at h1 h2 ⊢

theorem g4c_nub_satisfied (z : Assignment) (t : Term) : satisfied z (g4cNub t) = satisfied z t := by
  apply g3b_bool_eq
  rw [g4c_satisfied_spec,g4c_satisfied_spec]
  exact ⟨fun h l hl => h l ((g4c_nub_mem l t).mpr hl),fun h l hl => h l ((g4c_nub_mem l t).mp hl)⟩

def g4cNormBase (F : DNF) : DNF := keepItems g4cNoOpp (F.map g4cNub)

theorem g4c_norm_base_shape (F : DNF) (w : Nat) (hw : WidthBound F w) :
    Normalized (g4cNormBase F) ∧ WidthBound (g4cNormBase F) w := by
  constructor
  · intro t ht
    obtain ⟨hm,hc⟩ := (keepItems_mem g4cNoOpp (F.map g4cNub) t).mp ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
    subst t
    exact ⟨(g4c_noopp_iff _).mp hc,g4c_nub_nodup u⟩
  · intro t ht
    obtain ⟨hm,_⟩ := (keepItems_mem g4cNoOpp (F.map g4cNub) t).mp ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
    subst t
    exact Nat.le_trans (g4c_nub_length u) (hw u hu)

theorem g4c_evalDNF_spec (z : Assignment) : ∀ F,
    evalDNF z F = true ↔ ∃ t, t ∈ F ∧ satisfied z t = true
  | [] => by
    constructor
    · intro h; cases h
    · rintro ⟨t,ht,_⟩; cases ht
  | t::ts => by
    constructor
    · intro h
      cases ht : satisfied z t with
      | true => exact ⟨t,List.Mem.head ts,ht⟩
      | false =>
        have hh : evalDNF z ts = true := by simpa only [evalDNF,ht,Bool.false_or] using h
        obtain ⟨u,hu,hs⟩ := (g4c_evalDNF_spec z ts).mp hh
        exact ⟨u,List.mem_cons_of_mem t hu,hs⟩
    · rintro ⟨u,hu,hs⟩
      exact evalDNF_true_of_mem z u hs (t::ts) hu

theorem g4c_norm_base_eval (z : Assignment) (F : DNF) : evalDNF z (g4cNormBase F) = evalDNF z F := by
  apply g3b_bool_eq
  rw [g4c_evalDNF_spec,g4c_evalDNF_spec]
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨hm,_⟩ := (keepItems_mem g4cNoOpp (F.map g4cNub) t).mp ht
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
    subst t
    exact ⟨u,hu,(g4c_nub_satisfied z u).symm.trans hs⟩
  · rintro ⟨t,ht,hs⟩
    have hh := (g4c_nub_satisfied z t).trans hs
    refine ⟨g4cNub t,?_,hh⟩
    apply (keepItems_mem g4cNoOpp (F.map g4cNub) _).mpr
    exact ⟨List.mem_map.mpr ⟨t,ht,rfl⟩,(g4c_noopp_iff _).mpr (g4c_satisfied_noopp z _ hh)⟩

/-- The normalized base DNF is used in the actual G1 bound, while the tree
computes the original (possibly non-normalized) requested formula. -/
theorem g4c_norm_base_tree (decode : Nat → RCAddress) (xs : List RowState) (F : G3BDNF) (w d : Nat)
    (hw : g3bWidth F w)
    (hd : cdtDepth (canonicalCDT (g4cNormBase (g4cBaseDNF decode F)) (realizeRows xs)) ≤ d) :
    ∃ T, g3TreeOK (g4FreeCount (g4cBaseState decode xs).survivors) d
      (fun b => g3bEval ((g4cBaseState decode xs).val b) F) T := by
  let mask := xs.map g4cFreeRow
  let NF := g4cNormBase (g4cBaseDNF decode F)
  let U := canonicalCDT NF (realizeRows xs)
  let T := g4cCDTTree xs U
  have hn : Normalized NF := (g4c_norm_base_shape _ w (g4c_base_width decode F w hw)).1
  refine ⟨g4RestrictTree mask T,Nat.le_trans (g4_restrict_depth mask T) (Nat.le_trans (g4c_cdt_depth xs U) hd),?_⟩
  intro b hb
  have hb' : b.length = g4FreeCount mask := hb
  have hl : (g4Embed mask b).length = xs.length := by rw [g4_embed_length]; exact List.length_map _
  rw [g4_restrict_eval mask b hb' T]
  have he := g4c_cdt_eval xs (g4Embed mask b) hl U (canonical_complete _ _ hn)
  have hf := canonical_semantics NF (realizeRows xs) (g4cResolve xs (g4Embed mask b)) hn
    (g4c_resolve_refines xs _) (g4c_resolve_fixed xs _)
  exact (Option.some.inj (he.trans hf)).trans ((g4c_norm_base_eval _ _).trans (g4c_base_eval decode xs b F).symm)

theorem g4c_norm_base_bad_le (a q L N w d : Nat) (decode : Nat → RCAddress) (F : G3BDNF)
    (hw : g3bWidth F w) :
    g4cBadMass (g4cBaseLaw a q L N decode) d [F] ≤ badMass (g4cNormBase (g4cBaseDNF decode F)) a q L N (d+1) := by
  unfold g4cBadMass g4cBaseLaw badMass
  rw [g4c_push_mass]
  apply tcMass_mono
  intro xs _
  by_cases hd : cdtDepth (canonicalCDT (g4cNormBase (g4cBaseDNF decode F)) (realizeRows xs)) ≤ d
  · have hc := g4c_norm_base_tree decode xs F w d hw hd
    have hg : g4cGood (g4cBaseState decode xs) d [F] = true := by
      apply (g4c_good_iff _ _ _).mpr
      intro G hG
      rcases List.mem_cons.mp hG with he | he
      · subst G; exact hc
      · exact False.elim (List.not_mem_nil he)
    have hn' : ¬ d+1 ≤ cdtDepth (canonicalCDT (g4cNormBase (g4cBaseDNF decode F)) (realizeRows xs)) := by omega
    simp only [hg,Bool.not_true,g4bIndicator,Bool.false_eq_true,reduceIte,Nat.mul_zero,badWeight,ite_eq_right hn',Nat.le_refl]
  · have hh : d+1 ≤ cdtDepth (canonicalCDT (g4cNormBase (g4cBaseDNF decode F)) (realizeRows xs)) := by omega
    rw [badWeight,ite_eq_left hh]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (wordWeight (rowP a q L) xs) (g4b_indicator_le (!(g4cGood (g4cBaseState decode xs) d [F])))

theorem g4c_good_cons (l : G4BLower) (d : Nat) (F : G3BDNF) (Fs : List G3BDNF) :
    g4cGood l d (F::Fs) = (g4cGood l d [F] && g4cGood l d Fs) := by
  unfold g4cGood
  simp only [List.all_cons,List.all_nil,Bool.and_true]

theorem g4c_bad_pointwise (l : G4BLower) (d : Nat) : ∀ Fs,
    g4bIndicator (!(g4cGood l d Fs)) ≤ massSum (fun F => g4bIndicator (!(g4cGood l d [F]))) Fs
  | [] => Nat.le_refl _
  | F::Fs => by
    have ih := g4c_bad_pointwise l d Fs
    rw [g4c_good_cons]
    cases h : g4cGood l d [F] <;> cases hh : g4cGood l d Fs <;>
      simp [h,hh,g4bIndicator,massSum] at ih ⊢ <;> omega

theorem g4c_bad_union (law : List G4BLower) (d : Nat) (Fs : List G3BDNF) :
    g4cBadMass law d Fs ≤ massSum (fun F => g4cBadMass law d [F]) Fs := by
  unfold g4cBadMass
  rw [bt_mass_swap (fun F l => g4bIndicator (!(g4cGood l d [F]))) law Fs]
  exact tcMass_mono _ _ law (fun l _ => g4c_bad_pointwise l d Fs)

/-- Uniform base of the recursive induction, with an exact integer numeric
margin. The source law is literally the weighted G1 singleton universe.
No lower-certificate or probability hypothesis is supplied. -/
theorem g4c_base_uniform (a q L N H w d den num : Nat) (decode : Nat → RCAddress)
    (ha : a ≤ q) (hq : q ≤ fixedP a q L) (hmarg : q*L ≤ 2*fixedQ a q L)
    (hqpos : 0 < q) (hB : 0 < fixedQ a q L) (hc : 8*a*w < q)
    (hbudget : den*(H*((fixedP a q L)^N*(8*a*w)^(d+1))) ≤
      num*(q^d*(fixedQ a q L)^N*(q-8*a*w))) :
    g4cUniform (g4cBaseLaw a q L N decode) H w d den num := by
  let law := g4cBaseLaw a q L N decode
  let D := q^d*(fixedQ a q L)^N*(q-8*a*w)
  let C := (fixedP a q L)^N*(8*a*w)^(d+1)
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (positive_nat_power q hqpos d) (positive_nat_power _ hB N)) (by omega)
  intro Fs hH hw
  have hpoint : ∀ F, F ∈ Fs → D*g4cBadMass law d [F] ≤ C*law.length := by
    intro F hF
    let NF := g4cNormBase (g4cBaseDNF decode F)
    have hshape := g4c_norm_base_shape (g4cBaseDNF decode F) w (g4c_base_width decode F w (hw F hF))
    have h := switching_tail_bound NF a q L N w d hshape.1 hshape.2 ha hq hmarg hqpos hc
    calc
      _ ≤ D*badMass NF a q L N (d+1) := Nat.mul_le_mul_left _ (g4c_norm_base_bad_le a q L N w d decode F (hw F hF))
      _ ≤ C*law.length := by
        rw [show law.length = (rowDenominator q L)^N from g4c_base_total a q L N ha decode]
        simpa only [D,C,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have hs : D*g4cBadMass law d Fs ≤ (H*C)*law.length := by
    calc
      _ ≤ D*massSum (fun F => g4cBadMass law d [F]) Fs := Nat.mul_le_mul_left _ (g4c_bad_union law d Fs)
      _ = massSum (fun F => D*g4cBadMass law d [F]) Fs := (massSum_scale _ _ _).symm
      _ ≤ massSum (fun _ : G3BDNF => C*law.length) Fs := tcMass_mono _ _ Fs hpoint
      _ = Fs.length*(C*law.length) := by rw [massSum_const,Nat.mul_comm]
      _ ≤ H*(C*law.length) := Nat.mul_le_mul_right _ hH
      _ = _ := (Nat.mul_assoc H C law.length).symm
  exact g4b_budget_apply D (H*C) law.length (g4cBadMass law d Fs) num den hD hs hbudget

/-! Static layer presentation and finite induction. The translation belongs
 to the layer specification, not to an outcome. Its normalization and
 finite-vocabulary size bound will be constructed in G4c2. -/
structure G4CParams where
  H : Nat
  w : Nat
  d : Nat
  den : Nat
  num : Nat

structure G4CStage where
  lower : G4CParams
  upper : G4CParams
  ds : MarkerDomains
  C : List RCAddress
  addr : Nat → Option RCAddress
  K : Nat → G3BDNF
  translate : G3BDNF → List G3BSymbolicTerm
  B : Nat
  M : Nat
  k : Nat
  rounds : Nat
  L : Nat
  T : Nat

def g4cQ (p : G4CStage) : Nat := 4*((p.k+1+p.upper.w)*p.lower.d)
def g4cD (p : G4CStage) : Nat := p.lower.den*p.L^p.rounds*p.upper.w^(p.upper.w*p.rounds)
def g4cC (p : G4CStage) : Nat :=
  (p.upper.w+1)^((p.upper.w+1)*p.rounds)*
    (p.lower.den*(p.upper.H*(4*p.upper.w)^p.rounds)+p.lower.num*p.L^p.rounds)+
  p.L^p.rounds*p.upper.w^(p.upper.w*p.rounds)*p.lower.num

structure G4CStageOK (p : G4CStage) : Prop where
  depthPos : 0 < p.lower.d
  denPos : 0 < p.lower.den
  widthPos : 1 ≤ p.upper.w
  kernelWidthPos : 1 ≤ p.T
  alphabetPos : 0 < p.L
  markerND : markerND p.ds
  markerSize : ∀ r, r < p.ds.length → p.L ≤ (markerDomain p.ds r).length
  markerMargin : 2*(p.rounds*p.upper.w) ≤ p.L
  addresses : p.C.length ≤ p.B
  termBudget : p.M ≤ 2^p.k
  lowerWidth : p.lower.w = p.upper.w*p.T
  lowerBudget : g4LowerBudget p.B p.M p.upper.w p.rounds p.upper.H ≤ p.lower.H
  upperDepth : p.upper.d = p.rounds*((p.k+1+p.upper.w)*p.lower.d)
  kernelWidth : ∀ r, g3bWidth (p.K r) p.T
  budget : p.upper.den*g4cC p ≤ p.upper.num*g4cD p
  size : ∀ F, g3bWidth F p.upper.w → (p.translate F).length ≤ p.M
  width : ∀ F, g3bWidth F p.upper.w → ∀ t, t ∈ p.translate F →
    t.lower.length+t.pos.length+t.neg.length ≤ p.upper.w
  covered : ∀ F, g3bWidth F p.upper.w → ∀ t, t ∈ p.translate F →
    ∀ a, a ∈ t.pos ∨ a ∈ t.neg → a ∈ p.C
  normalized : ∀ F, g3bWidth F p.upper.w → ∀ t, t ∈ p.translate F →
    ∀ a, a ∈ t.pos → ∀ b, b ∈ t.neg → a.1 ≠ b.1
  semantics : ∀ F, g3bWidth F p.upper.w → ∀ l : G4BLower, ∀ g m b,
    g3bEval ((g4cStep p.addr p.K l g m).val b) F =
      g4Truth g (g3bActive l.val p.K (g4Embed (g4bProject l.survivors m) b))
        (g3Formula (g3bFormula l.val (p.translate F)) (g4Embed (g4bProject l.survivors m) b))

def g4cStageLaw (N : Nat) (p : G4CStage) (law : List G4BLower) : List G4BLower :=
  g4cExtend N (g4cQ p) p.ds p.addr p.K law

def g4cAtParams (law : List G4BLower) (p : G4CParams) : Prop :=
  g4cUniform law p.H p.w p.d p.den p.num

theorem g4c_stage_original (N : Nat) (p : G4CStage) (law : List G4BLower)
    (h : ∀ l, l ∈ law → l.survivors.length = N) :
    ∀ x, x ∈ g4cStageLaw N p law → x.survivors.length = N :=
  g4c_extend_original N (g4cQ p) p.ds p.addr p.K law h

theorem g4c_stage_total (N : Nat) (p : G4CStage) (law : List G4BLower) (h : G4CStageOK p) :
    (g4cStageLaw N p law).length = law.length*((g4cQ p)^N*markerCount p.ds) :=
  g4c_extend_total N (g4cQ p) p.ds p.addr p.K law (g4b_Q_positive p.k p.lower.d p.upper.w h.depthPos)

/-- One recursive step: the two G4b lower-family premises are constructed
from the preceding uniform guarantee on the unconditional law. No good
flag, hidden-world-dependent selection or lower certificate is a premise. -/
theorem g4c_stage_uniform (N : Nat) (p : G4CStage) (law : List G4BLower) (hp : G4CStageOK p)
    (hN : ∀ l, l ∈ law → l.survivors.length = N)
    (hIH : g4cAtParams law p.lower) : g4cAtParams (g4cStageLaw N p law) p.upper := by
  intro Fs hH hw
  let SF := Fs.map p.translate
  let good := g4cBatchGood p.lower.d p.upper.w p.rounds p.C p.K SF
  let Q := g4cQ p
  let newLaw := g4cStageLaw N p law
  have hQ : 0 < Q := g4b_Q_positive p.k p.lower.d p.upper.w hp.depthPos
  have hlen : SF.length ≤ p.upper.H := by simpa only [SF,List.length_map] using hH
  have hwidth : ∀ F, F ∈ SF → ∀ t, t ∈ F → t.lower.length+t.pos.length+t.neg.length ≤ p.upper.w := by
    intro F hF
    obtain ⟨G,hG,he⟩ := List.mem_map.mp hF
    rw [← he]
    exact hp.width G (hw G hG)
  have hsize : ∀ F, F ∈ SF → F.length ≤ p.M := by
    intro F hF
    obtain ⟨G,hG,he⟩ := List.mem_map.mp hF
    rw [← he]
    exact hp.size G (hw G hG)
  have hC : ∀ F, F ∈ SF → ∀ t, t ∈ F → ∀ a, a ∈ t.pos ∨ a ∈ t.neg → a ∈ p.C := by
    intro F hF
    obtain ⟨G,hG,he⟩ := List.mem_map.mp hF
    rw [← he]
    exact hp.covered G (hw G hG)
  have hnorm : ∀ F, F ∈ SF → ∀ t, t ∈ F → ∀ a, a ∈ t.pos → ∀ b, b ∈ t.neg → a.1 ≠ b.1 := by
    intro F hF
    obtain ⟨G,hG,he⟩ := List.mem_map.mp hF
    rw [← he]
    exact hp.normalized G (hw G hG)
  have hsize' : ∀ F, F ∈ SF → F.length ≤ 2^p.k := fun F hF => Nat.le_trans (hsize F hF) hp.termBudget
  have hcert : ∀ ext l, l ∈ law → good l ext = true → g4bBatchCert p.lower.d p.upper.w p.rounds p.C p.K SF l ext :=
    fun ext l _ h => g4c_batch_certificate p.lower.d p.upper.w p.rounds p.C p.K SF l ext h
  have hlow : g4cUniform law p.lower.H (p.upper.w*p.T) p.lower.d p.lower.den p.lower.num := by
    rw [← hp.lowerWidth]
    exact hIH
  have hprob : ∀ ext, p.lower.den*g4bLowerBad law (fun _ => 1) good ext ≤ p.lower.num*massSum (fun _ => 1) law := by
    intro ext
    exact g4c_batch_probability law p.lower.d p.upper.w p.rounds p.B p.M p.upper.H p.T p.lower.den p.lower.num p.lower.H
      p.C p.K SF hlow hp.lowerBudget hp.addresses hlen hsize hp.kernelWidthPos hp.widthPos hp.kernelWidth hwidth ext
  have hM : 0 < markerCount p.ds := g4b_marker_positive p.ds (fun r hr => Nat.lt_of_lt_of_le hp.alphabetPos (hp.markerSize r hr))
  have hraw := g4b_one_layer_bound N p.k p.lower.d p.upper.w p.rounds p.L p.lower.den p.lower.num
    hp.depthPos hp.markerMargin law (fun _ => 1) good p.ds p.C p.K SF hN hsize' hwidth hC hnorm hcert hprob hp.markerND hp.markerSize hM
  have hbad : g4cBadMass newLaw p.upper.d Fs ≤ g4bFailureMass law (fun _ => 1) p.ds Q N p.K SF p.rounds good := by
    unfold g4cBadMass
    change massSum (fun l => g4bIndicator (!(g4cGood l p.upper.d Fs))) (g4cExtend N Q p.ds p.addr p.K law) ≤ _
    rw [g4c_extend_mass]
    unfold g4bFailureMass
    apply g4b_layer_mono
    intro l hl g _ m hm
    let x := g4cStep p.addr p.K l g m
    let failed := g4BadA p.K SF p.rounds (g4bOutcome l g m) || !(good l (tc2Lookup g))
    change g4bIndicator (!(g4cGood x p.upper.d Fs)) ≤ g4bIndicator failed
    cases hf : failed with
    | true => exact g4b_indicator_le _
    | false =>
      have trees := g4b_good_truth N p.k p.lower.d p.upper.w p.rounds l g m p.C p.K SF good
        (hN l hl) ((g4c_cube_member N m).mp hm) hsize' hwidth hC (hcert _ l hl) hf
      have hg : g4cGood x p.upper.d Fs = true := by
        apply (g4c_good_iff _ _ _).mpr
        intro F hF
        have hSF : p.translate F ∈ SF := List.mem_map.mpr ⟨F,hF,rfl⟩
        obtain ⟨T,ht⟩ := trees (p.translate F) hSF
        refine ⟨T,?_ ,?_⟩
        · rw [hp.upperDepth]; exact ht.1
        · intro b hb
          have hb' : b.length = g4FreeCount (g4bProject l.survivors m) := by
            have he : g4FreeCount x.survivors = g4FreeCount (g4bProject l.survivors m) := g4c_survive_count l.survivors m
            exact hb.trans he
          exact (ht.2 b hb').trans (hp.semantics F (hw F hF) l g m b).symm
      simp only [hg,Bool.not_true] <;> exact Nat.le_refl _
  have hC' : (p.upper.w+1)^((p.upper.w+1)*p.rounds)*
      (p.lower.den*(SF.length*(4*p.upper.w)^p.rounds)+p.lower.num*p.L^p.rounds)+
      p.L^p.rounds*p.upper.w^(p.upper.w*p.rounds)*p.lower.num ≤ g4cC p := by
    unfold g4cC
    have h1 := Nat.mul_le_mul_right ((4*p.upper.w)^p.rounds) hlen
    have h2 := Nat.mul_le_mul_left p.lower.den h1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 _)) _
  have htotal : g4bTotal law (fun _ => 1) p.ds Q N = newLaw.length := by
    unfold g4bTotal
    rw [massSum_const,Nat.one_mul]
    exact (g4c_stage_total N p law hp).symm
  have hb : g4cD p*g4cBadMass newLaw p.upper.d Fs ≤ g4cC p*newLaw.length := by
    calc
      _ ≤ g4cD p*g4bFailureMass law (fun _ => 1) p.ds Q N p.K SF p.rounds good := Nat.mul_le_mul_left _ hbad
      _ ≤ ((p.upper.w+1)^((p.upper.w+1)*p.rounds)*
          (p.lower.den*(SF.length*(4*p.upper.w)^p.rounds)+p.lower.num*p.L^p.rounds)+
          p.L^p.rounds*p.upper.w^(p.upper.w*p.rounds)*p.lower.num)*g4bTotal law (fun _ => 1) p.ds Q N := hraw
      _ ≤ g4cC p*g4bTotal law (fun _ => 1) p.ds Q N := Nat.mul_le_mul_right _ hC'
      _ = _ := by rw [htotal]
  have hD : 0 < g4cD p := Nat.mul_pos (Nat.mul_pos hp.denPos (positive_nat_power _ hp.alphabetPos _))
    (positive_nat_power _ hp.widthPos _)
  exact g4b_budget_apply (g4cD p) (g4cC p) newLaw.length (g4cBadMass newLaw p.upper.d Fs)
    p.upper.num p.upper.den hD hb hp.budget

/-! Finite tower recursion is over an explicit list of static stages
(starting at G1). Nothing in the sampling law uses the requested family. -/
inductive G4CPlan where
  | base (p : G4CParams)
  | push (prior : G4CPlan) (stage : G4CStage)

def g4cTop : G4CPlan → G4CParams
  | .base p => p
  | .push _ s => s.upper

def g4cBottom : G4CPlan → G4CParams
  | .base p => p
  | .push prior _ => g4cBottom prior

def g4cPlanOK : G4CPlan → Prop
  | .base _ => True
  | .push prior p => g4cPlanOK prior ∧ p.lower = g4cTop prior ∧ G4CStageOK p

def g4cTowerLaw (a q L N : Nat) (decode : Nat → RCAddress) : G4CPlan → List G4BLower
  | .base _ => g4cBaseLaw a q L N decode
  | .push prior p => g4cStageLaw N p (g4cTowerLaw a q L N decode prior)

def g4cTowerTotal (q L N : Nat) : G4CPlan → Nat
  | .base _ => (rowDenominator q L)^N
  | .push prior p => g4cTowerTotal q L N prior*((g4cQ p)^N*markerCount p.ds)

theorem g4c_tower_original (a q L N : Nat) (decode : Nat → RCAddress) : ∀ plan,
    ∀ l, l ∈ g4cTowerLaw a q L N decode plan → l.survivors.length = N
  | .base _,l,hl => g4c_base_original a q L N decode l hl
  | .push prior p,l,hl => g4c_stage_original N p _ (g4c_tower_original a q L N decode prior) l hl

theorem g4c_tower_total (a q L N : Nat) (decode : Nat → RCAddress) (ha : a ≤ q) : ∀ plan,
    g4cPlanOK plan → (g4cTowerLaw a q L N decode plan).length = g4cTowerTotal q L N plan
  | .base _,_ => g4c_base_total a q L N ha decode
  | .push prior p,h => by
    change (g4cStageLaw N p (g4cTowerLaw a q L N decode prior)).length = _
    rw [g4c_stage_total N p _ h.2.2,g4c_tower_total a q L N decode ha prior h.1] <;> rfl

theorem g4c_tower_from_base (a q L N : Nat) (decode : Nat → RCAddress) : ∀ plan,
    g4cPlanOK plan → g4cAtParams (g4cBaseLaw a q L N decode) (g4cBottom plan) →
    g4cAtParams (g4cTowerLaw a q L N decode plan) (g4cTop plan)
  | .base _,_,h => h
  | .push prior p,h,hbase => by
    have ih := g4c_tower_from_base a q L N decode prior h.1 hbase
    apply g4c_stage_uniform N p _ h.2.2 (g4c_tower_original a q L N decode prior)
    rw [h.2.1]
    exact ih

/-- Actual G1 base + induction over all supplied finite layers.
All remaining mathematical premises are static: normalization/translation,
row coverage, widths and numerical margins. No per-layer probability or
certificate hypothesis is left. This does not yet construct the stage
presentation from GI1 machine syntax or establish its asymptotic margins. -/
theorem g4c_tower_switching (a q L N : Nat) (decode : Nat → RCAddress) (plan : G4CPlan)
    (hp : g4cPlanOK plan) (ha : a ≤ q) (hq : q ≤ fixedP a q L) (hmarg : q*L ≤ 2*fixedQ a q L)
    (hqpos : 0 < q) (hB : 0 < fixedQ a q L) (hc : 8*a*(g4cBottom plan).w < q)
    (hbudget : (g4cBottom plan).den*((g4cBottom plan).H*((fixedP a q L)^N*(8*a*(g4cBottom plan).w)^((g4cBottom plan).d+1))) ≤
      (g4cBottom plan).num*(q^(g4cBottom plan).d*(fixedQ a q L)^N*(q-8*a*(g4cBottom plan).w))) :
    g4cAtParams (g4cTowerLaw a q L N decode plan) (g4cTop plan) :=
  g4c_tower_from_base a q L N decode plan hp
    (g4c_base_uniform a q L N (g4cBottom plan).H (g4cBottom plan).w (g4cBottom plan).d
      (g4cBottom plan).den (g4cBottom plan).num decode ha hq hmarg hqpos hB hc hbudget)


#print axioms g4c_flat_mem
#print axioms g4c_flat_mass
#print axioms g4c_repeat_mem
#print axioms g4c_repeat_mass
#print axioms g4c_push_mass
#print axioms g4c_push_member
#print axioms g4c_nodes_member
#print axioms g4c_pool_leaf
#print axioms g4c_pool_depth
#print axioms g4c_pool_complete
#print axioms g4c_cube_member
#print axioms g4c_has_tree_iff
#print axioms g4c_good_iff
#print axioms g4c_batch_certificate
#print axioms g4c_batch_probability
#print axioms g4c_survive_length
#print axioms g4c_survive_count
#print axioms g4c_extend_mass
#print axioms g4c_extend_total
#print axioms g4c_extend_member
#print axioms g4c_extend_original
#print axioms g4c_resolve_refines
#print axioms g4c_resolve_fixed
#print axioms g4c_cdt_depth
#print axioms g4c_cdt_eval
#print axioms g4c_base_conj
#print axioms g4c_base_eval
#print axioms g4c_base_width
#print axioms g4c_base_tree
#print axioms g4c_base_total
#print axioms g4c_base_original
#print axioms g4c_base_bad_le
#print axioms g4c_nub_mem
#print axioms g4c_nub_length
#print axioms g4c_nub_nodup
#print axioms g4c_noopp_iff
#print axioms g4c_satisfied_spec
#print axioms g4c_satisfied_noopp
#print axioms g4c_nub_satisfied
#print axioms g4c_norm_base_shape
#print axioms g4c_evalDNF_spec
#print axioms g4c_norm_base_eval
#print axioms g4c_norm_base_tree
#print axioms g4c_norm_base_bad_le
#print axioms g4c_good_cons
#print axioms g4c_bad_pointwise
#print axioms g4c_bad_union
#print axioms g4c_base_uniform
#print axioms g4c_stage_original
#print axioms g4c_stage_total
#print axioms g4c_stage_uniform
#print axioms g4c_tower_original
#print axioms g4c_tower_total
#print axioms g4c_tower_from_base
#print axioms g4c_tower_switching

end GlobalSingletonEncoding


/-! G4c2: finite vocabulary with a total, permanently inactive default.
The previous universal quantifier over Nat IDs is retained. Unknown IDs
are not passed through to arbitrary lower valuations. A finite dictionary
and an inactive dummy row provide a total semantics on every valuation.
Enumeration uses padded words, followed by sound row normalization.
No bound on the original number of DNF terms is needed. -/
namespace GlobalSingletonEncoding

-- The default lawful BEq instance can pull in classical choice through
-- its proof. Use direct, constructive list membership in this module.
local instance (priority := high) g4dDecidableMem {α : Type} [DecidableEq α] (a : α)
    (xs : List α) : Decidable (a ∈ xs) :=
  match xs with
  | [] => isFalse List.not_mem_nil
  | b::bs =>
    match (inferInstance : Decidable (a = b)), g4dDecidableMem a bs with
    | isTrue h, _ => isTrue (List.mem_cons.mpr (Or.inl h))
    | isFalse _, isTrue t => isTrue (List.mem_cons.mpr (Or.inr t))
    | isFalse h, isFalse t => isFalse (fun p => (List.mem_cons.mp p).elim h t)

abbrev G4DEntries := List (Nat × RCAddress)
abbrev G4DSlot := Sum Nat RCAddress
abbrev G4DAtom := G4DSlot × Bool

def g4dFind (fallback : RCAddress) (i : Nat) : G4DEntries → RCAddress
  | [] => fallback
  | (j,p)::es => if i=j then p else g4dFind fallback i es

def g4dAddresses (rows : Nat) (es : G4DEntries) : List RCAddress :=
  (rows,0)::es.map Prod.snd

def g4dAddr (rows : Nat) (D : List Nat) (es : G4DEntries) (i : Nat) : Option RCAddress :=
  if i ∈ D then none else some (g4dFind (rows,0) i es)

def g4dKernel (rows : Nat) (K : Nat → G3BDNF) (r : Nat) : G3BDNF :=
  if r < rows then K r else []

theorem g4d_find_covered (fallback : RCAddress) (i : Nat) : ∀ es : G4DEntries,
    g4dFind fallback i es ∈ fallback::es.map Prod.snd
  | [] => List.Mem.head []
  | (j,p)::es => by
    by_cases h : i=j
    · simp only [g4dFind,ite_eq_left h,List.map,List.mem_cons]
      exact Or.inr (Or.inl True.intro)
    · have hi := g4d_find_covered fallback i es
      rw [g4dFind,ite_eq_right h]
      rcases List.mem_cons.mp hi with he | ht
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem p ht)

theorem g4d_find_missing (fallback : RCAddress) (i : Nat) : ∀ es : G4DEntries,
    i ∉ es.map Prod.fst → g4dFind fallback i es = fallback
  | [],_ => rfl
  | (j,p)::es,h => by
    have hn : i ≠ j := fun he => h (List.mem_cons.mpr (Or.inl he))
    rw [g4dFind,ite_eq_right hn]
    exact g4d_find_missing fallback i es (fun hm => h (List.mem_cons_of_mem j hm))

theorem g4d_addr_lower (rows : Nat) (D : List Nat) (es : G4DEntries) (i : Nat) :
    g4dAddr rows D es i = none ↔ i ∈ D := by
  by_cases h : i ∈ D
  · constructor
    · intro _; exact h
    · intro _; simp only [g4dAddr,ite_eq_left h]
  · constructor
    · intro he
      simp only [g4dAddr,ite_eq_right h] at he
      cases he
    · intro hm; exact False.elim (h hm)

theorem g4d_addr_upper (rows : Nat) (D : List Nat) (es : G4DEntries) (i : Nat) (p : RCAddress)
    (h : g4dAddr rows D es i = some p) : p ∈ g4dAddresses rows es := by
  by_cases hi : i ∈ D
  · simp only [g4dAddr,ite_eq_left hi] at h
    cases h
  · have he : g4dFind (rows,0) i es = p := by
      apply Option.some.inj
      simpa only [g4dAddr,ite_eq_right hi] using h
    rw [← he]
    exact g4d_find_covered (rows,0) i es

theorem g4d_addr_missing (rows : Nat) (D : List Nat) (es : G4DEntries) (i : Nat)
    (hd : i ∉ D) (he : i ∉ es.map Prod.fst) : g4dAddr rows D es i = some (rows,0) := by
  rw [g4dAddr,ite_eq_right hd,g4d_find_missing _ _ _ he]

theorem g4d_kernel_width (rows T : Nat) (K : Nat → G3BDNF)
    (h : ∀ r, r < rows → g3bWidth (K r) T) : ∀ r, g3bWidth (g4dKernel rows K r) T := by
  intro r
  by_cases hr : r < rows
  · rw [g4dKernel,ite_eq_left hr]; exact h r hr
  · rw [g4dKernel,ite_eq_right hr]
    intro t ht; cases ht

/-- The default is false even for an arbitrary lower valuation and an
arbitrary marker vector, including vectors longer than the actual layer. -/
theorem g4d_unknown_false (rows : Nat) (D : List Nat) (es : G4DEntries) (K : Nat → G3BDNF)
    (l : G4BLower) (g : List Nat) (m b : List Bool) (i : Nat)
    (hd : i ∉ D) (he : i ∉ es.map Prod.fst) :
    (g4cStep (g4dAddr rows D es) (g4dKernel rows K) l g m).val b i = false := by
  simp only [g4cStep, g4d_addr_missing rows D es i hd he]
  simp only [tc2Actual,g3bActive,g4dKernel,Nat.lt_irrefl,reduceIte,g3bEval,List.any_nil] <;> rfl

/-! Finite signed alphabet and padded word enumeration. A padding word
may encode the same term more than once; the entire enumeration, including
all such duplicates, is bounded by its exact length. -/
def g4dEncode (addr : Nat → Option RCAddress) (l : G3BLit) : G4DAtom :=
  match addr l.1 with
  | none => (.inl l.1,l.2)
  | some p => (.inr p,l.2)

def g4dSlots (D : List Nat) (C : List RCAddress) : List G4DSlot :=
  D.map Sum.inl ++ C.map Sum.inr

def g4dSigns (u : G4DSlot) : List (Option G4DAtom) := [some (u,false),some (u,true)]

def g4dAlphabet (D : List Nat) (C : List RCAddress) : List (Option G4DAtom) :=
  none::g4cFlat g4dSigns (g4dSlots D C)

theorem g4d_signs_length : ∀ ls : List G4DSlot, (g4cFlat g4dSigns ls).length = 2*ls.length
  | [] => rfl
  | u::us => by
    simp only [g4cFlat,g4dSigns,List.length_append,List.length_cons,List.length_nil,g4d_signs_length us]
    omega

theorem g4d_alphabet_length (D : List Nat) (C : List RCAddress) :
    (g4dAlphabet D C).length = 2*(D.length+C.length)+1 := by
  simp only [g4dAlphabet,List.length_cons,g4d_signs_length,g4dSlots,List.length_append,List.length_map]

theorem g4d_alphabet_slot (D : List Nat) (C : List RCAddress) (u : G4DSlot) (b : Bool)
    (h : u ∈ g4dSlots D C) : some (u,b) ∈ g4dAlphabet D C := by
  apply List.mem_cons_of_mem
  apply (g4c_flat_mem g4dSigns (some (u,b)) _).mpr
  refine ⟨u,h,?_⟩
  cases b <;> simp [g4dSigns]

theorem g4d_encode_covered (rows : Nat) (D : List Nat) (es : G4DEntries) (l : G3BLit) :
    some (g4dEncode (g4dAddr rows D es) l) ∈ g4dAlphabet D (g4dAddresses rows es) := by
  cases h : g4dAddr rows D es l.1 with
  | none =>
    have hl := (g4d_addr_lower rows D es l.1).mp h
    rw [g4dEncode,h]
    apply g4d_alphabet_slot
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨l.1,hl,rfl⟩))
  | some p =>
    have hp := g4d_addr_upper rows D es l.1 p h
    rw [g4dEncode,h]
    apply g4d_alphabet_slot
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))

theorem g4d_alphabet_upper (D : List Nat) (C : List RCAddress) (p : RCAddress) (b : Bool)
    (h : some ((Sum.inr p : G4DSlot),b) ∈ g4dAlphabet D C) : p ∈ C := by
  rcases List.mem_cons.mp h with he | ht
  · cases he
  · obtain ⟨u,hu,hs⟩ := (g4c_flat_mem g4dSigns _ _).mp ht
    have he : u = Sum.inr p := by
      change some ((Sum.inr p : G4DSlot),b) ∈ [some (u,false),some (u,true)] at hs
      rcases List.mem_cons.mp hs with he | hh
      · exact (congrArg Prod.fst (Option.some.inj he)).symm
      · rcases List.mem_cons.mp hh with he | hz
        · exact (congrArg Prod.fst (Option.some.inj he)).symm
        · cases hz
    subst u
    rcases List.mem_append.mp hu with hl | hr
    · obtain ⟨i,_,he⟩ := List.mem_map.mp hl
      cases he
    · obtain ⟨q,hq,he⟩ := List.mem_map.mp hr
      have hh : q=p := Sum.inr.inj he
      subst q; exact hq

def g4dTrim : List (Option G4DAtom) → List G4DAtom
  | [] => []
  | none::ws => g4dTrim ws
  | some a::ws => a::g4dTrim ws

def g4dPad : Nat → List G4DAtom → List (Option G4DAtom)
  | 0,_ => []
  | n+1,[] => none::g4dPad n []
  | n+1,a::as => some a::g4dPad n as

theorem g4d_trim_length : ∀ ws, (g4dTrim ws).length ≤ ws.length
  | [] => Nat.le_refl _
  | none::ws => by
    exact Nat.le_trans (g4d_trim_length ws) (Nat.le_succ _)
  | some a::ws => Nat.succ_le_succ (g4d_trim_length ws)

theorem g4d_trim_mem (a : G4DAtom) : ∀ ws,
    a ∈ g4dTrim ws → some a ∈ ws
  | [],h => False.elim (List.not_mem_nil h)
  | none::ws,h => List.mem_cons_of_mem _ (g4d_trim_mem a ws h)
  | some b::ws,h => by
    rcases List.mem_cons.mp h with he | ht
    · subst a; exact List.Mem.head _
    · exact List.mem_cons_of_mem _ (g4d_trim_mem a ws ht)

theorem g4d_pad_length : ∀ n as, (g4dPad n as).length = n
  | 0,_ => rfl
  | n+1,[] => by simp only [g4dPad,List.length_cons,g4d_pad_length n []]
  | n+1,a::as => by simp only [g4dPad,List.length_cons,g4d_pad_length n as]

theorem g4d_pad_roundtrip : ∀ n as, as.length ≤ n → g4dTrim (g4dPad n as) = as
  | 0,[],_ => rfl
  | 0,a::as,h => by simp only [List.length_cons] at h; omega
  | n+1,[],_ => g4d_pad_roundtrip n [] (Nat.zero_le n)
  | n+1,a::as,h => by
    have hl : as.length ≤ n := by simp only [List.length_cons] at h; omega
    simp only [g4dPad,g4dTrim,g4d_pad_roundtrip n as hl]

theorem g4d_pad_member (A : List (Option G4DAtom)) (hn : none ∈ A) : ∀ n as,
    (∀ a, a ∈ as → some a ∈ A) → ∀ x, x ∈ g4dPad n as → x ∈ A
  | 0,_,_,_,hx => False.elim (List.not_mem_nil hx)
  | n+1,[],h,x,hx => by
    rcases List.mem_cons.mp hx with he | ht
    · subst x; exact hn
    · exact g4d_pad_member A hn n [] h x ht
  | n+1,a::as,h,x,hx => by
    rcases List.mem_cons.mp hx with he | ht
    · subst x; exact h a (List.Mem.head _)
    · exact g4d_pad_member A hn n as (fun b hb => h b (List.mem_cons_of_mem a hb)) x ht

def g4dSelect (addr : Nat → Option RCAddress) (D : List Nat) (C : List RCAddress)
    (w : Nat) (F : G3BDNF) : List (List (Option G4DAtom)) :=
  keepItems (fun ws => decide (g4dTrim ws ∈ F.map (fun t => t.map (g4dEncode addr))))
    (finiteWords (g4dAlphabet D C) w)

theorem g4d_select_sound (addr : Nat → Option RCAddress) (D : List Nat) (C : List RCAddress)
    (w : Nat) (F : G3BDNF) (ws : List (Option G4DAtom))
    (h : ws ∈ g4dSelect addr D C w F) :
    ws.length = w ∧ (∀ a, a ∈ ws → a ∈ g4dAlphabet D C) ∧
      ∃ t, t ∈ F ∧ t.map (g4dEncode addr) = g4dTrim ws := by
  obtain ⟨hu,hm⟩ := (keepItems_mem _ _ ws).mp h
  obtain ⟨hl,ha⟩ := (finiteWords_mem (g4dAlphabet D C) w ws).mp hu
  have ht : g4dTrim ws ∈ F.map (fun t => t.map (g4dEncode addr)) := of_decide_eq_true hm
  obtain ⟨t,ht,he⟩ := List.mem_map.mp ht
  exact ⟨hl,ha,t,ht,he⟩

theorem g4d_select_complete (rows : Nat) (D : List Nat) (es : G4DEntries)
    (w : Nat) (F : G3BDNF) (hw : g3bWidth F w) (t : G3BConj) (ht : t ∈ F) :
    ∃ ws, ws ∈ g4dSelect (g4dAddr rows D es) D (g4dAddresses rows es) w F ∧
      g4dTrim ws = t.map (g4dEncode (g4dAddr rows D es)) := by
  let as := t.map (g4dEncode (g4dAddr rows D es))
  let ws := g4dPad w as
  have hl : as.length ≤ w := by simpa only [as,List.length_map] using hw t ht
  have he : g4dTrim ws = as := g4d_pad_roundtrip w as hl
  refine ⟨ws,?_,he⟩
  apply (keepItems_mem _ _ ws).mpr
  constructor
  · apply (finiteWords_mem _ w ws).mpr
    refine ⟨g4d_pad_length w as,?_⟩
    apply g4d_pad_member _ (List.Mem.head _) w as
    intro a ha
    obtain ⟨l,_,he⟩ := List.mem_map.mp ha
    subst a
    exact g4d_encode_covered rows D es l
  · apply decide_eq_true
    rw [he]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩

theorem g4d_keep_length {α : Type} (p : α → Bool) : ∀ xs, (keepItems p xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | x::xs => by
    have h := g4d_keep_length p xs
    cases he : p x with
    | false => simpa only [keepItems,he,Bool.false_eq_true,reduceIte,List.length_cons] using Nat.le_trans h (Nat.le_succ xs.length)
    | true => simpa only [keepItems,he,reduceIte,List.length_cons] using Nat.succ_le_succ h

/-! Split a word into lower, positive-upper and negative-upper literals.
Raw truth is factored into three independent conjunctions. -/
def g4dSplit : List G4DAtom → G3BSymbolicTerm
  | [] => ⟨[],[],[]⟩
  | (.inl i,b)::as => let t := g4dSplit as; ⟨(i,b)::t.lower,t.pos,t.neg⟩
  | (.inr p,true)::as => let t := g4dSplit as; ⟨t.lower,p::t.pos,t.neg⟩
  | (.inr p,false)::as => let t := g4dSplit as; ⟨t.lower,t.pos,p::t.neg⟩

def g4dRawTruth (v : Nat → Bool) (g : List Nat) (active : Nat → Bool) (t : G3BSymbolicTerm) : Bool :=
  (g3bConj v t.lower && t.pos.all (tc2Actual g active)) && t.neg.all (fun p => !(tc2Actual g active p))

def g4dAtomTruth (v : Nat → Bool) (g : List Nat) (active : Nat → Bool) (a : G4DAtom) : Bool :=
  match a.1 with
  | .inl i => g3bLit v (i,a.2)
  | .inr p => if a.2 then tc2Actual g active p else !(tc2Actual g active p)

def g4dValue (addr : Nat → Option RCAddress) (v : Nat → Bool) (g : List Nat)
    (active : Nat → Bool) (i : Nat) : Bool :=
  match addr i with
  | none => v i
  | some p => tc2Actual g active p

theorem g4d_raw_spec (v : Nat → Bool) (g : List Nat) (active : Nat → Bool) (t : G3BSymbolicTerm) :
    g4dRawTruth v g active t = true ↔ g3bConj v t.lower = true ∧
      (∀ p, p ∈ t.pos → tc2Actual g active p = true) ∧
      (∀ p, p ∈ t.neg → tc2Actual g active p = false) := by
  unfold g4dRawTruth
  rw [tc2_and_spec,tc2_and_spec,tc2_all_spec (tc2Actual g active) t.pos,
    tc2_all_spec (fun p => !(tc2Actual g active p)) t.neg]
  constructor
  · rintro ⟨⟨hl,hp⟩,hn⟩
    refine ⟨hl,hp,?_⟩
    intro p h
    have hh := hn p h
    cases he : tc2Actual g active p with
    | false => rfl
    | true => rw [he] at hh; cases hh
  · rintro ⟨hl,hp,hn⟩
    exact ⟨⟨hl,hp⟩,fun p h => by rw [hn p h] <;> rfl⟩

theorem g4d_raw_term (v : Nat → Bool) (g : List Nat) (active : Nat → Bool) (t : G3BSymbolicTerm) :
    g4dRawTruth v g active t = g4TermValue g active ⟨g3bConj v t.lower,t.pos,t.neg⟩ := by
  apply g3b_bool_eq
  rw [g4d_raw_spec,g4_term_value_spec]

theorem g4d_split_width : ∀ as,
    (g4dSplit as).lower.length+(g4dSplit as).pos.length+(g4dSplit as).neg.length = as.length
  | [] => rfl
  | (.inl i,b)::as => by
    have h := g4d_split_width as
    simp only [g4dSplit,List.length_cons]; omega
  | (.inr p,true)::as => by
    have h := g4d_split_width as
    simp only [g4dSplit,List.length_cons]; omega
  | (.inr p,false)::as => by
    have h := g4d_split_width as
    simp only [g4dSplit,List.length_cons]; omega

theorem g4d_split_covered (C : List RCAddress) : ∀ as,
    (∀ p b, ((Sum.inr p : G4DSlot),b) ∈ as → p ∈ C) →
    ∀ p, p ∈ (g4dSplit as).pos ∨ p ∈ (g4dSplit as).neg → p ∈ C
  | [],_,p,h => h.elim (fun he => False.elim (List.not_mem_nil he)) (fun he => False.elim (List.not_mem_nil he))
  | (.inl i,b)::as,h,p,hp =>
    g4d_split_covered C as (fun q s hq => h q s (List.mem_cons_of_mem _ hq)) p hp
  | (.inr q,true)::as,h,p,hp => by
    have ih := g4d_split_covered C as (fun q s hq => h q s (List.mem_cons_of_mem _ hq)) p
    rcases hp with hp | hp
    · rcases List.mem_cons.mp hp with he | ht
      · subst p; exact h q true (List.Mem.head _)
      · exact ih (Or.inl ht)
    · exact ih (Or.inr hp)
  | (.inr q,false)::as,h,p,hp => by
    have ih := g4d_split_covered C as (fun q s hq => h q s (List.mem_cons_of_mem _ hq)) p
    rcases hp with hp | hp
    · exact ih (Or.inl hp)
    · rcases List.mem_cons.mp hp with he | ht
      · subst p; exact h q false (List.Mem.head _)
      · exact ih (Or.inr ht)

theorem g4d_split_eval (v : Nat → Bool) (g : List Nat) (active : Nat → Bool) : ∀ as,
    g4dRawTruth v g active (g4dSplit as) = as.all (g4dAtomTruth v g active)
  | [] => rfl
  | (.inl i,b)::as => by
    have h := g4d_split_eval v g active as
    let t := g4dSplit as
    change (((g3bLit v (i,b) && g3bConj v t.lower) && t.pos.all (tc2Actual g active)) &&
      t.neg.all (fun p => !(tc2Actual g active p))) =
      (g3bLit v (i,b) && as.all (g4dAtomTruth v g active))
    rw [← h]
    change _ = (g3bLit v (i,b) && ((g3bConj v t.lower && t.pos.all (tc2Actual g active)) && t.neg.all (fun p => !(tc2Actual g active p))))
    cases g3bLit v (i,b) <;> cases g3bConj v t.lower <;> cases t.pos.all (tc2Actual g active) <;> cases t.neg.all (fun p => !(tc2Actual g active p)) <;> rfl
  | (.inr p,true)::as => by
    have h := g4d_split_eval v g active as
    let t := g4dSplit as
    change ((g3bConj v t.lower && (tc2Actual g active p && t.pos.all (tc2Actual g active))) &&
      t.neg.all (fun p => !(tc2Actual g active p))) =
      (tc2Actual g active p && as.all (g4dAtomTruth v g active))
    rw [← h]
    change _ = (tc2Actual g active p && ((g3bConj v t.lower && t.pos.all (tc2Actual g active)) && t.neg.all (fun p => !(tc2Actual g active p))))
    cases tc2Actual g active p <;> cases g3bConj v t.lower <;> cases t.pos.all (tc2Actual g active) <;> cases t.neg.all (fun p => !(tc2Actual g active p)) <;> rfl
  | (.inr p,false)::as => by
    have h := g4d_split_eval v g active as
    let t := g4dSplit as
    change ((g3bConj v t.lower && t.pos.all (tc2Actual g active)) &&
      (!(tc2Actual g active p) && t.neg.all (fun p => !(tc2Actual g active p)))) =
      (!(tc2Actual g active p) && as.all (g4dAtomTruth v g active))
    rw [← h]
    change _ = (!(tc2Actual g active p) && ((g3bConj v t.lower && t.pos.all (tc2Actual g active)) && t.neg.all (fun p => !(tc2Actual g active p))))
    cases tc2Actual g active p <;> cases g3bConj v t.lower <;> cases t.pos.all (tc2Actual g active) <;> cases t.neg.all (fun p => !(tc2Actual g active p)) <;> rfl

theorem g4d_encode_lit (addr : Nat → Option RCAddress) (v : Nat → Bool) (g : List Nat)
    (active : Nat → Bool) (l : G3BLit) :
    g4dAtomTruth v g active (g4dEncode addr l) = g3bLit (g4dValue addr v g active) l := by
  rcases l with ⟨i,b⟩
  cases h : addr i with
  | none => simp only [g4dEncode,h,g4dAtomTruth,g3bLit,g4dValue]
  | some p =>
    cases b <;> cases he : tc2Actual g active p <;>
      simp only [g4dEncode,h,g4dAtomTruth,g3bLit,g4dValue,he] <;> rfl

theorem g4d_encode_conj (addr : Nat → Option RCAddress) (v : Nat → Bool) (g : List Nat)
    (active : Nat → Bool) : ∀ t,
    g4dRawTruth v g active (g4dSplit (t.map (g4dEncode addr))) = g3bConj (g4dValue addr v g active) t := by
  intro t
  rw [g4d_split_eval]
  induction t with
  | nil => rfl
  | cons l ls ih =>
    change (g4dAtomTruth v g active (g4dEncode addr l) && (ls.map (g4dEncode addr)).all (g4dAtomTruth v g active)) =
      (g3bLit (g4dValue addr v g active) l && g3bConj (g4dValue addr v g active) ls)
    rw [g4d_encode_lit,ih]

/-! Row normalization. An exactly opposite marker literal makes the term
false. Other negatives in a row already required positive are redundant.
Two differing positive addresses in the same row are allowed syntactically;
they already make the conjunction false. -/
def g4dNoConflict (t : G3BSymbolicTerm) : Bool := t.neg.all (fun p => decide (p ∉ t.pos))

def g4dNoRow (ps : List RCAddress) (p : RCAddress) : Bool :=
  ps.all (fun q => decide (q.1 ≠ p.1))

def g4dPrune (t : G3BSymbolicTerm) : G3BSymbolicTerm :=
  ⟨t.lower,t.pos,keepItems (g4dNoRow t.pos) t.neg⟩

def g4dNormalize (t : G3BSymbolicTerm) : List G3BSymbolicTerm :=
  if g4dNoConflict t then [g4dPrune t] else []

theorem g4d_no_conflict (t : G3BSymbolicTerm) : g4dNoConflict t = true ↔
    ∀ p, p ∈ t.neg → p ∉ t.pos := by
  unfold g4dNoConflict
  rw [tc2_all_spec]
  exact ⟨fun h p hp => of_decide_eq_true (h p hp),fun h p hp => decide_eq_true (h p hp)⟩

theorem g4d_no_row (ps : List RCAddress) (p : RCAddress) : g4dNoRow ps p = true ↔
    ∀ q, q ∈ ps → q.1 ≠ p.1 := by
  unfold g4dNoRow
  rw [tc2_all_spec]
  exact ⟨fun h q hq => of_decide_eq_true (h q hq),fun h q hq => decide_eq_true (h q hq)⟩

theorem g4d_normalize_member (t u : G3BSymbolicTerm) (h : u ∈ g4dNormalize t) :
    g4dNoConflict t = true ∧ u = g4dPrune t := by
  cases he : g4dNoConflict t with
  | false => simp only [g4dNormalize,he,Bool.false_eq_true,reduceIte] at h; cases h
  | true =>
    have hh : u ∈ [g4dPrune t] := by simpa only [g4dNormalize,he,reduceIte] using h
    rcases List.mem_cons.mp hh with h | h
    · exact ⟨rfl,h⟩
    · cases h

theorem g4d_normalize_length (t : G3BSymbolicTerm) : (g4dNormalize t).length ≤ 1 := by
  cases h : g4dNoConflict t <;> simp [g4dNormalize,h]

theorem g4d_prune_width (t : G3BSymbolicTerm) :
    (g4dPrune t).lower.length+(g4dPrune t).pos.length+(g4dPrune t).neg.length ≤
      t.lower.length+t.pos.length+t.neg.length := by
  exact Nat.add_le_add_left (g4d_keep_length (g4dNoRow t.pos) t.neg) _

theorem g4d_prune_roles (t : G3BSymbolicTerm) : ∀ a, a ∈ (g4dPrune t).pos →
    ∀ b, b ∈ (g4dPrune t).neg → a.1 ≠ b.1 := by
  intro a ha b hb
  exact (g4d_no_row t.pos b).mp ((keepItems_mem _ _ b).mp hb).2 a ha

theorem g4d_prune_covered (t : G3BSymbolicTerm) (p : RCAddress)
    (h : p ∈ (g4dPrune t).pos ∨ p ∈ (g4dPrune t).neg) : p ∈ t.pos ∨ p ∈ t.neg := by
  exact h.elim Or.inl (fun h => Or.inr ((keepItems_mem _ _ p).mp h).1)

theorem g4d_raw_conflict (v : Nat → Bool) (g : List Nat) (active : Nat → Bool) (t : G3BSymbolicTerm)
    (h : g4dRawTruth v g active t = true) : g4dNoConflict t = true := by
  obtain ⟨_,hp,hn⟩ := (g4d_raw_spec v g active t).mp h
  apply (g4d_no_conflict t).mpr
  intro p hnmem hpmem
  have he := hp p hpmem
  rw [hn p hnmem] at he
  cases he

theorem g4d_prune_eval (v : Nat → Bool) (g : List Nat) (active : Nat → Bool) (t : G3BSymbolicTerm)
    (hc : g4dNoConflict t = true) :
    g4dRawTruth v g active (g4dPrune t) = g4dRawTruth v g active t := by
  apply g3b_bool_eq
  rw [g4d_raw_spec,g4d_raw_spec]
  constructor
  · rintro ⟨hl,hp,hn⟩
    refine ⟨hl,hp,?_⟩
    intro p hpneg
    cases ht : tc2Actual g active p with
    | false => rfl
    | true =>
      have hr : g4dNoRow t.pos p = true := by
        apply (g4d_no_row t.pos p).mpr
        intro q hq he
        have heq : q = p := tc2_actual_same_row g active p q ht (hp q hq) he
        exact (g4d_no_conflict t).mp hc p hpneg (heq ▸ hq)
      have hh := hn p ((keepItems_mem _ _ p).mpr ⟨hpneg,hr⟩)
      rw [ht] at hh; cases hh
  · rintro ⟨hl,hp,hn⟩
    exact ⟨hl,hp,fun p h => hn p ((keepItems_mem _ _ p).mp h).1⟩

theorem g4d_normalize_eval (v : Nat → Bool) (g : List Nat) (active : Nat → Bool) (t : G3BSymbolicTerm) :
    (∃ u, u ∈ g4dNormalize t ∧ g4dRawTruth v g active u = true) ↔ g4dRawTruth v g active t = true := by
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨hc,rfl⟩ := g4d_normalize_member t u hu
    rw [g4d_prune_eval v g active t hc] at he
    exact he
  · intro h
    have hc := g4d_raw_conflict v g active t h
    refine ⟨g4dPrune t,?_,?_⟩
    · simp only [g4dNormalize,hc,reduceIte]; exact List.Mem.head []
    · rw [g4d_prune_eval v g active t hc]; exact h

/-! Compile an unrestricted Nat-ID formula using the finite address quotient.
The output order is fixed by the enumeration and independent of outcomes. -/
def g4dTranslate (rows : Nat) (D : List Nat) (es : G4DEntries) (w : Nat) (F : G3BDNF) : List G3BSymbolicTerm :=
  g4cFlat (fun ws => g4dNormalize (g4dSplit (g4dTrim ws)))
    (g4dSelect (g4dAddr rows D es) D (g4dAddresses rows es) w F)

theorem g4d_flat_length_le {α β : Type} (f : α → List β) (hf : ∀ x, (f x).length ≤ 1) : ∀ xs,
    (g4cFlat f xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | x::xs => by
    have h := g4d_flat_length_le f hf xs
    simp only [g4cFlat,List.length_append,List.length_cons]
    have hx := hf x
    omega

theorem g4d_translate_size (rows : Nat) (D : List Nat) (es : G4DEntries) (w : Nat) (F : G3BDNF) :
    (g4dTranslate rows D es w F).length ≤ (2*(D.length+(g4dAddresses rows es).length)+1)^w := by
  calc
    _ ≤ (g4dSelect (g4dAddr rows D es) D (g4dAddresses rows es) w F).length :=
      g4d_flat_length_le _ (fun ws => g4d_normalize_length (g4dSplit (g4dTrim ws))) _
    _ ≤ (finiteWords (g4dAlphabet D (g4dAddresses rows es)) w).length := g4d_keep_length _ _
    _ = _ := by rw [finiteWords_length,g4d_alphabet_length]

theorem g4d_translate_shape (rows : Nat) (D : List Nat) (es : G4DEntries) (w : Nat) (F : G3BDNF)
    (t : G3BSymbolicTerm) (ht : t ∈ g4dTranslate rows D es w F) :
    t.lower.length+t.pos.length+t.neg.length ≤ w ∧
    (∀ a, a ∈ t.pos ∨ a ∈ t.neg → a ∈ g4dAddresses rows es) ∧
    (∀ a, a ∈ t.pos → ∀ b, b ∈ t.neg → a.1 ≠ b.1) := by
  obtain ⟨ws,hs,hu⟩ := (g4c_flat_mem _ t _).mp ht
  obtain ⟨hl,ha,_⟩ := g4d_select_sound _ _ _ w F ws hs
  obtain ⟨_,he⟩ := g4d_normalize_member _ t hu
  subst t
  refine ⟨?_,?_,g4d_prune_roles _⟩
  · apply Nat.le_trans (g4d_prune_width _)
    rw [g4d_split_width,← hl]
    exact g4d_trim_length ws
  · intro a h
    apply g4d_split_covered (g4dAddresses rows es) (g4dTrim ws) _ a (g4d_prune_covered _ a h)
    intro p b hp
    exact g4d_alphabet_upper D _ p b (ha _ (g4d_trim_mem _ ws hp))

theorem g4d_translate_eval (rows : Nat) (D : List Nat) (es : G4DEntries) (w : Nat) (F : G3BDNF)
    (hw : g3bWidth F w) (v : Nat → Bool) (g : List Nat) (active : Nat → Bool) :
    g3bEval (g4dValue (g4dAddr rows D es) v g active) F =
      (g4dTranslate rows D es w F).any (g4dRawTruth v g active) := by
  apply g3b_bool_eq
  rw [g3b_eval_spec,List.any_eq_true]
  constructor
  · rintro ⟨t,ht,hv⟩
    obtain ⟨ws,hs,he⟩ := g4d_select_complete rows D es w F hw t ht
    have hh : g4dRawTruth v g active (g4dSplit (g4dTrim ws)) = true := by
      rw [he,g4d_encode_conj]; exact hv
    obtain ⟨u,hu,he⟩ := (g4d_normalize_eval v g active _).mpr hh
    exact ⟨u,(g4c_flat_mem _ u _).mpr ⟨ws,hs,hu⟩,he⟩
  · rintro ⟨u,hu,hv⟩
    obtain ⟨ws,hs,hm⟩ := (g4c_flat_mem _ u _).mp hu
    obtain ⟨_,_,t,ht,he⟩ := g4d_select_sound _ _ _ w F ws hs
    have hh := (g4d_normalize_eval v g active (g4dSplit (g4dTrim ws))).mp ⟨u,hm,hv⟩
    rw [← he,g4d_encode_conj] at hh
    exact ⟨t,ht,hh⟩

theorem g4d_truth_symbolic (val : List Bool → Nat → Bool) (g : List Nat) (active : Nat → Bool)
    (b : List Bool) : ∀ F : List G3BSymbolicTerm,
    F.any (g4dRawTruth (val b) g active) = g4Truth g active (g3Formula (g3bFormula val F) b)
  | [] => rfl
  | t::ts => by
    change (g4dRawTruth (val b) g active t || ts.any (g4dRawTruth (val b) g active)) =
      (g4TermValue g active ⟨g3bConj (val b) t.lower,t.pos,t.neg⟩ || g4Truth g active (g3Formula (g3bFormula val ts) b))
    rw [g4d_raw_term,g4d_truth_symbolic val g active b ts]

theorem g4d_stage_semantics (rows : Nat) (D : List Nat) (es : G4DEntries) (K : Nat → G3BDNF)
    (w : Nat) (F : G3BDNF) (hw : g3bWidth F w) (l : G4BLower) (g : List Nat) (m b : List Bool) :
    g3bEval ((g4cStep (g4dAddr rows D es) (g4dKernel rows K) l g m).val b) F =
      g4Truth g (g3bActive l.val (g4dKernel rows K) (g4Embed (g4bProject l.survivors m) b))
        (g3Formula (g3bFormula l.val (g4dTranslate rows D es w F)) (g4Embed (g4bProject l.survivors m) b)) := by
  let old := g4Embed (g4bProject l.survivors m) b
  let active := g3bActive l.val (g4dKernel rows K) old
  change g3bEval (g4dValue (g4dAddr rows D es) (l.val old) g active) F = _
  rw [g4d_translate_eval rows D es w F hw (l.val old) g active]
  exact g4d_truth_symbolic l.val g active old _

/-! Instantiate every syntactic field of the existing static contract. The
remaining fields are genuine numerical margins and kernel widths. -/
structure G4DInput where
  lower : G4CParams
  upper : G4CParams
  ds : MarkerDomains
  D : List Nat
  entries : G4DEntries
  K : Nat → G3BDNF
  k : Nat
  rounds : Nat
  L : Nat
  T : Nat

def g4dB (p : G4DInput) : Nat := p.D.length+(g4dAddresses p.ds.length p.entries).length

def g4dM (p : G4DInput) : Nat := (2*g4dB p+1)^p.upper.w

def g4dStage (p : G4DInput) : G4CStage :=
  { lower := p.lower, upper := p.upper, ds := p.ds
    C := g4dAddresses p.ds.length p.entries
    addr := g4dAddr p.ds.length p.D p.entries
    K := g4dKernel p.ds.length p.K
    translate := g4dTranslate p.ds.length p.D p.entries p.upper.w
    B := g4dB p, M := g4dM p, k := p.k, rounds := p.rounds, L := p.L, T := p.T }

structure G4DInputOK (p : G4DInput) : Prop where
  depthPos : 0 < p.lower.d
  denPos : 0 < p.lower.den
  widthPos : 1 ≤ p.upper.w
  kernelWidthPos : 1 ≤ p.T
  alphabetPos : 0 < p.L
  markerND : markerND p.ds
  markerSize : ∀ r, r < p.ds.length → p.L ≤ (markerDomain p.ds r).length
  markerMargin : 2*(p.rounds*p.upper.w) ≤ p.L
  termBudget : g4dM p ≤ 2^p.k
  lowerWidth : p.lower.w = p.upper.w*p.T
  lowerBudget : g4LowerBudget (g4dB p) (g4dM p) p.upper.w p.rounds p.upper.H ≤ p.lower.H
  upperDepth : p.upper.d = p.rounds*((p.k+1+p.upper.w)*p.lower.d)
  kernelWidth : ∀ r, r < p.ds.length → g3bWidth (p.K r) p.T
  budget : p.upper.den*g4cC (g4dStage p) ≤ p.upper.num*g4cD (g4dStage p)

/-- No translation, size, coverage, normalization or semantic hypothesis
is supplied. They are proved for the constructed finite dictionary. -/
theorem g4d_stage_ok (p : G4DInput) (h : G4DInputOK p) : G4CStageOK (g4dStage p) := by
  refine {
    depthPos := h.depthPos
    denPos := h.denPos
    widthPos := h.widthPos
    kernelWidthPos := h.kernelWidthPos
    alphabetPos := h.alphabetPos
    markerND := h.markerND
    markerSize := h.markerSize
    markerMargin := h.markerMargin
    addresses := ?_
    termBudget := h.termBudget
    lowerWidth := h.lowerWidth
    lowerBudget := h.lowerBudget
    upperDepth := h.upperDepth
    kernelWidth := g4d_kernel_width p.ds.length p.T p.K h.kernelWidth
    budget := h.budget
    size := ?_
    width := ?_
    covered := ?_
    normalized := ?_
    semantics := ?_ }
  · change (g4dAddresses p.ds.length p.entries).length ≤ p.D.length+(g4dAddresses p.ds.length p.entries).length
    omega
  · intro F _; exact g4d_translate_size p.ds.length p.D p.entries p.upper.w F
  · intro F _ t ht
    exact (g4d_translate_shape p.ds.length p.D p.entries p.upper.w F t ht).1
  · intro F _ t ht
    exact (g4d_translate_shape p.ds.length p.D p.entries p.upper.w F t ht).2.1
  · intro F _ t ht
    exact (g4d_translate_shape p.ds.length p.D p.entries p.upper.w F t ht).2.2
  · intro F hw l g m b
    exact g4d_stage_semantics p.ds.length p.D p.entries p.K p.upper.w F hw l g m b

inductive G4DPlan where
  | base (p : G4CParams)
  | push (prior : G4DPlan) (layer : G4DInput)

def g4dPlan : G4DPlan → G4CPlan
  | .base p => .base p
  | .push prior p => .push (g4dPlan prior) (g4dStage p)

def g4dPlanOK : G4DPlan → Prop
  | .base _ => True
  | .push prior p => g4dPlanOK prior ∧ p.lower = g4cTop (g4dPlan prior) ∧ G4DInputOK p

theorem g4d_plan_ok : ∀ plan, g4dPlanOK plan → g4cPlanOK (g4dPlan plan)
  | .base _,_ => True.intro
  | .push prior p,h => ⟨g4d_plan_ok prior h.1,h.2.1,g4d_stage_ok p h.2.2⟩

/-- End-to-end finite switching for the constructed dictionary presentation,
with only numerical margins and input kernel-width requirements remaining.
A separate GI1 syntax/ID catalog adapter must identify the intended tower. -/
theorem g4d_dictionary_switching (a q L N : Nat) (decode : Nat → RCAddress) (plan : G4DPlan)
    (hp : g4dPlanOK plan) (ha : a ≤ q) (hq : q ≤ fixedP a q L) (hmarg : q*L ≤ 2*fixedQ a q L)
    (hqpos : 0 < q) (hB : 0 < fixedQ a q L) (hc : 8*a*(g4cBottom (g4dPlan plan)).w < q)
    (hbudget : (g4cBottom (g4dPlan plan)).den*((g4cBottom (g4dPlan plan)).H*((fixedP a q L)^N*(8*a*(g4cBottom (g4dPlan plan)).w)^((g4cBottom (g4dPlan plan)).d+1))) ≤
      (g4cBottom (g4dPlan plan)).num*(q^(g4cBottom (g4dPlan plan)).d*(fixedQ a q L)^N*(q-8*a*(g4cBottom (g4dPlan plan)).w))) :
    g4cAtParams (g4cTowerLaw a q L N decode (g4dPlan plan)) (g4cTop (g4dPlan plan)) :=
  g4c_tower_switching a q L N decode (g4dPlan plan) (g4d_plan_ok plan hp) ha hq hmarg hqpos hB hc hbudget

/-! A concrete dense catalog. This is an abstract numbering of every
address in every supplied marker domain, not a claim about Turing-machine
syntax. All new IDs lie above the preceding contiguous prefix. -/
def g4dRows (r : Nat) : MarkerDomains → List RCAddress
  | [] => []
  | d::ds => d.map (fun a => (r,a)) ++ g4dRows (r+1) ds

def g4dNumber (i : Nat) : List RCAddress → G4DEntries
  | [] => []
  | p::ps => (i,p)::g4dNumber (i+1) ps

def g4dDenseEntries (offset : Nat) (ds : MarkerDomains) : G4DEntries :=
  g4dNumber offset (g4dRows 0 ds)

theorem g4d_rows_length : ∀ ds r, (g4dRows r ds).length = massSum List.length ds
  | [],_ => rfl
  | d::ds,r => by
    simp only [g4dRows,List.length_append,List.length_map,massSum,g4d_rows_length ds (r+1)]

theorem g4d_rows_cover : ∀ ds start r a, r < ds.length → a ∈ markerDomain ds r →
    (start+r,a) ∈ g4dRows start ds
  | [],_,r,_,hr,_ => False.elim (Nat.not_lt_zero r hr)
  | d::ds,start,0,a,_,ha => by
    change (start+0,a) ∈ d.map (fun x => (start,x)) ++ g4dRows (start+1) ds
    apply List.mem_append.mpr
    exact Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)
  | d::ds,start,r+1,a,hr,ha => by
    have hh : r < ds.length := by simp only [List.length_cons] at hr; omega
    have hm := g4d_rows_cover ds (start+1) r a hh ha
    have he : start+(r+1) = start+1+r := by omega
    rw [he]
    exact List.mem_append.mpr (Or.inr hm)

theorem g4d_number_cover : ∀ ps i p, p ∈ ps → ∃ j, (j,p) ∈ g4dNumber i ps
  | [],_,_,h => False.elim (List.not_mem_nil h)
  | q::qs,i,p,h => by
    rcases List.mem_cons.mp h with he | ht
    · subst p; exact ⟨i,List.Mem.head _⟩
    · obtain ⟨j,hj⟩ := g4d_number_cover qs (i+1) p ht
      exact ⟨j,List.mem_cons_of_mem _ hj⟩

theorem g4d_number_bounds : ∀ ps i j p, (j,p) ∈ g4dNumber i ps → i ≤ j ∧ j < i+ps.length
  | [],_,_,_,h => False.elim (List.not_mem_nil h)
  | q::qs,i,j,p,h => by
    rcases List.mem_cons.mp h with he | ht
    · have hj := congrArg Prod.fst he
      simp only [List.length_cons]
      constructor <;> omega
    · obtain ⟨hl,hh⟩ := g4d_number_bounds qs (i+1) j p ht
      simp only [List.length_cons]
      constructor <;> omega

theorem g4d_number_length : ∀ ps i, (g4dNumber i ps).length = ps.length
  | [],_ => rfl
  | p::ps,i => by simp only [g4dNumber,List.length_cons,g4d_number_length ps (i+1)]

theorem g4d_number_keys : ∀ ps i, ((g4dNumber i ps).map Prod.fst).Nodup
  | [],_ => List.nodup_nil
  | p::ps,i => by
    change (i::(g4dNumber (i+1) ps).map Prod.fst).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_,g4d_number_keys ps (i+1)⟩
    intro h
    obtain ⟨e,he,hh⟩ := List.mem_map.mp h
    rcases e with ⟨j,q⟩
    change j=i at hh
    subst j
    have hb := (g4d_number_bounds ps (i+1) i q he).1
    omega

theorem g4d_find_present (fallback : RCAddress) (i : Nat) (p : RCAddress) : ∀ es : G4DEntries,
    (es.map Prod.fst).Nodup → (i,p) ∈ es → g4dFind fallback i es = p
  | [],_,h => False.elim (List.not_mem_nil h)
  | (j,q)::es,hn,h => by
    rcases List.mem_cons.mp h with he | ht
    · have hj : i=j := congrArg Prod.fst he
      have hp : p=q := congrArg Prod.snd he
      subst j; subst q
      simp only [g4dFind,ite_true]
    · have hnd := List.nodup_cons.mp hn
      have hne : i ≠ j := by
        intro he
        apply hnd.1
        exact List.mem_map.mpr ⟨(i,p),ht,he⟩
      rw [g4dFind,ite_eq_right hne]
      exact g4d_find_present fallback i p es hnd.2 ht

theorem g4d_dense_address (ds : MarkerDomains) (offset r a : Nat)
    (hr : r < ds.length) (ha : a ∈ markerDomain ds r) :
    ∃ i, offset ≤ i ∧ i < offset+(g4dRows 0 ds).length ∧
      g4dAddr ds.length (digitAlphabet offset) (g4dDenseEntries offset ds) i = some (r,a) := by
  have hrow : (r,a) ∈ g4dRows 0 ds := by
    simpa only [Nat.zero_add] using g4d_rows_cover ds 0 r a hr ha
  obtain ⟨i,hi⟩ := g4d_number_cover (g4dRows 0 ds) offset (r,a) hrow
  obtain ⟨hl,hh⟩ := g4d_number_bounds (g4dRows 0 ds) offset i (r,a) hi
  refine ⟨i,hl,hh,?_⟩
  have hn : i ∉ digitAlphabet offset := fun hm => Nat.not_lt_of_ge hl ((digitAlphabet_mem offset i).mp hm)
  rw [g4dAddr,ite_eq_right hn]
  have he := g4d_find_present (ds.length,0) i (r,a) (g4dDenseEntries offset ds)
    (g4d_number_keys (g4dRows 0 ds) offset) hi
  rw [he]

theorem g4d_fit_lookup : ∀ ds xs r, markerFit ds xs → r < ds.length →
    ∃ a, a ∈ markerDomain ds r ∧ tc2Lookup xs r = some a
  | [],_,r,_,h => False.elim (Nat.not_lt_zero r h)
  | d::ds,[],_,h,_ => False.elim h
  | d::ds,x::xs,0,h,_ => ⟨x,h.1,rfl⟩
  | d::ds,x::xs,r+1,h,hr => by
    have hh : r < ds.length := by simp only [List.length_cons] at hr; omega
    exact g4d_fit_lookup ds xs r h.2 hh

theorem g4d_dense_B (ds : MarkerDomains) (offset : Nat) :
    (digitAlphabet offset).length+(g4dAddresses ds.length (g4dDenseEntries offset ds)).length =
      offset+massSum List.length ds+1 := by
  simp only [digitAlphabet_length,g4dAddresses,g4dDenseEntries,List.length_cons,List.length_map,g4d_number_length,g4d_rows_length,Nat.add_assoc]

/-- At a realized active row, exactly the sampled address is true and a
catalog ID naming it exists. Inactive rows have no true addresses. -/
theorem g4d_row_gi1 (ds : MarkerDomains) (xs : List Nat) (active : Nat → Bool) (offset r : Nat)
    (hf : markerFit ds xs) (hr : r < ds.length) :
    ∃ a, a ∈ markerDomain ds r ∧
      (∃ i, offset ≤ i ∧ i < offset+(g4dRows 0 ds).length ∧
        g4dAddr ds.length (digitAlphabet offset) (g4dDenseEntries offset ds) i = some (r,a)) ∧
      ∀ b, tc2Actual xs active (r,b) = true ↔ active r = true ∧ b = a := by
  obtain ⟨a,ha,hl⟩ := g4d_fit_lookup ds xs r hf hr
  refine ⟨a,ha,g4d_dense_address ds offset r a hr ha,?_⟩
  intro b
  rw [tc2_actual_spec]
  constructor
  · rintro ⟨hact,ht⟩
    have he := (tc2_lookup_test b xs r).mp ht
    rw [hl] at he
    exact ⟨hact,(Option.some.inj he).symm⟩
  · rintro ⟨hact,he⟩
    subst b
    exact ⟨hact,(tc2_lookup_test a xs r).mpr hl⟩

/-- A dense input is produced without requiring arbitrary address coverage
from the caller. The old IDs remain unchanged, and the B budget includes
one inactive default coordinate. -/
def g4dDenseInput (lower upper : G4CParams) (ds : MarkerDomains) (offset : Nat)
    (K : Nat → G3BDNF) (k rounds L T : Nat) : G4DInput :=
  ⟨lower,upper,ds,digitAlphabet offset,g4dDenseEntries offset ds,K,k,rounds,L,T⟩

theorem g4d_dense_input_B (lower upper : G4CParams) (ds : MarkerDomains) (offset : Nat)
    (K : Nat → G3BDNF) (k rounds L T : Nat) :
    g4dB (g4dDenseInput lower upper ds offset K k rounds L T) = offset+massSum List.length ds+1 :=
  g4d_dense_B ds offset

theorem g4d_dense_lower_value (lower upper : G4CParams) (ds : MarkerDomains) (offset : Nat)
    (K : Nat → G3BDNF) (k rounds L T : Nat) (l : G4BLower) (g : List Nat) (m b : List Bool) (i : Nat)
    (hi : i < offset) :
    (g4cStep (g4dStage (g4dDenseInput lower upper ds offset K k rounds L T)).addr
      (g4dStage (g4dDenseInput lower upper ds offset K k rounds L T)).K l g m).val b i =
      l.val (g4Embed (g4bProject l.survivors m) b) i := by
  have h := (g4d_addr_lower ds.length (digitAlphabet offset) (g4dDenseEntries offset ds) i).mpr
    ((digitAlphabet_mem offset i).mpr hi)
  change (g4cStep (g4dAddr ds.length (digitAlphabet offset) (g4dDenseEntries offset ds))
    (g4dKernel ds.length K) l g m).val b i = _
  simp only [g4cStep,h]

/-! Base numbering and recursive construction of consecutive catalogs. -/
theorem g4d_uniform_sum (L : Nat) : ∀ N, massSum List.length (uniformMarkerDomains L N) = N*L
  | 0 => by simp only [uniformMarkerDomains,massSum,Nat.zero_mul]
  | N+1 => by
    simp only [uniformMarkerDomains,massSum,digitAlphabet_length,g4d_uniform_sum L N,Nat.succ_mul,Nat.add_comm]

def g4dBaseDecode (N L : Nat) (i : Nat) : RCAddress :=
  g4dFind (N,0) i (g4dDenseEntries 0 (uniformMarkerDomains L N))

theorem g4d_uniform_domain (L : Nat) : ∀ N r, r < N → markerDomain (uniformMarkerDomains L N) r = digitAlphabet L
  | 0,r,h => False.elim (Nat.not_lt_zero r h)
  | N+1,0,_ => rfl
  | N+1,r+1,h => g4d_uniform_domain L N r (by omega)

theorem g4d_base_address (N L r a : Nat) (hr : r < N) (ha : a < L) :
    ∃ i, i < N*L ∧ g4dBaseDecode N L i = (r,a) := by
  let ds := uniformMarkerDomains L N
  have hd : ds.length = N := uniform_marker_length L N
  have hr' : r < ds.length := by rw [hd]; exact hr
  have hm : a ∈ markerDomain ds r := by
    change a ∈ markerDomain (uniformMarkerDomains L N) r
    rw [g4d_uniform_domain L N r hr]
    exact (digitAlphabet_mem L a).mpr ha
  have hrow : (r,a) ∈ g4dRows 0 ds := by
    simpa only [Nat.zero_add] using g4d_rows_cover ds 0 r a hr' hm
  obtain ⟨i,hi⟩ := g4d_number_cover (g4dRows 0 ds) 0 (r,a) hrow
  have hbound := (g4d_number_bounds (g4dRows 0 ds) 0 i (r,a) hi).2
  change i < 0+(g4dRows 0 (uniformMarkerDomains L N)).length at hbound
  rw [Nat.zero_add,g4d_rows_length,g4d_uniform_sum L N] at hbound
  exact ⟨i,hbound,g4d_find_present (N,0) i (r,a) (g4dDenseEntries 0 ds)
    (g4d_number_keys (g4dRows 0 ds) 0) hi⟩

theorem g4d_base_missing (N L i : Nat) (h : N*L ≤ i) : g4dBaseDecode N L i = (N,0) := by
  unfold g4dBaseDecode
  apply g4d_find_missing
  intro hm
  obtain ⟨e,he,hh⟩ := List.mem_map.mp hm
  rcases e with ⟨j,p⟩
  change j=i at hh
  subst j
  have hb := (g4d_number_bounds (g4dRows 0 (uniformMarkerDomains L N)) 0 i p he).2
  rw [Nat.zero_add,g4d_rows_length,g4d_uniform_sum L N] at hb
  omega

theorem g4d_base_unknown (a q N L i : Nat) (hi : N*L ≤ i) (l : G4BLower)
    (hl : l ∈ g4cBaseLaw a q L N (g4dBaseDecode N L)) (b : List Bool) : l.val b i = false := by
  obtain ⟨xs,hxs,rfl⟩ := g4c_push_member _ _ _ l hl
  have hlen := ((finiteWords_mem (pAlphabet L) N xs).mp hxs).1
  have ht := realizeRows_tail xs N (by omega)
  change g4cBaseVal (g4dBaseDecode N L) xs b i = false
  unfold g4cBaseVal
  rw [g4d_base_missing N L i hi]
  simp only [g4cResolve,ht]

theorem g4d_dense_missing (ds : MarkerDomains) (offset i : Nat)
    (hi : offset+(g4dRows 0 ds).length ≤ i) :
    i ∉ digitAlphabet offset ∧ i ∉ (g4dDenseEntries offset ds).map Prod.fst := by
  constructor
  · intro h
    have ht := (digitAlphabet_mem offset i).mp h
    omega
  · intro h
    obtain ⟨e,he,hh⟩ := List.mem_map.mp h
    rcases e with ⟨j,p⟩
    change j=i at hh
    subst j
    have ht := (g4d_number_bounds (g4dRows 0 ds) offset i p he).2
    omega

structure G4DDenseLayer where
  upper : G4CParams
  ds : MarkerDomains
  K : Nat → G3BDNF
  k : Nat
  rounds : Nat
  L : Nat
  T : Nat

inductive G4DDenseTower where
  | base (params : G4CParams)
  | push (prior : G4DDenseTower) (layer : G4DDenseLayer)

def g4dTopParams : G4DDenseTower → G4CParams
  | .base p => p
  | .push _ p => p.upper

def g4dRealSize (baseSize : Nat) : G4DDenseTower → Nat
  | .base _ => baseSize
  | .push prior p => g4dRealSize baseSize prior + (g4dRows 0 p.ds).length

def g4dLayerInput (baseSize : Nat) (prior : G4DDenseTower) (p : G4DDenseLayer) : G4DInput :=
  g4dDenseInput (g4dTopParams prior) p.upper p.ds (g4dRealSize baseSize prior) p.K p.k p.rounds p.L p.T

def g4dBuildTower (baseSize : Nat) : G4DDenseTower → G4DPlan
  | .base p => .base p
  | .push prior p => .push (g4dBuildTower baseSize prior) (g4dLayerInput baseSize prior p)

def g4dKernelScope (p : G4DDenseLayer) (offset : Nat) : Prop :=
  ∀ r, r < p.ds.length → ∀ t, t ∈ p.K r → ∀ l, l ∈ t → l.1 < offset

def g4dDenseOK (baseSize : Nat) : G4DDenseTower → Prop
  | .base _ => True
  | .push prior p => g4dDenseOK baseSize prior ∧ G4DInputOK (g4dLayerInput baseSize prior p) ∧
      g4dKernelScope p (g4dRealSize baseSize prior)

theorem g4d_build_top (baseSize : Nat) (tower : G4DDenseTower) :
    g4cTop (g4dPlan (g4dBuildTower baseSize tower)) = g4dTopParams tower := by
  cases tower <;> rfl

theorem g4d_build_ok (baseSize : Nat) : ∀ tower, g4dDenseOK baseSize tower →
    g4dPlanOK (g4dBuildTower baseSize tower)
  | .base _,_ => True.intro
  | .push prior p,h => by
    refine ⟨g4d_build_ok baseSize prior h.1,?_,h.2.1⟩
    exact (g4d_build_top baseSize prior).symm

def g4dDenseLaw (a q L N : Nat) (tower : G4DDenseTower) : List G4BLower :=
  g4cTowerLaw a q L N (g4dBaseDecode N L) (g4dPlan (g4dBuildTower (N*L) tower))

/-- Unknown IDs are false on every realized tower outcome, even outside the
residual cube. The dense vocabulary grows only by the actual layer size. -/
theorem g4d_dense_law_unknown (a q L N : Nat) : ∀ tower,
    ∀ l, l ∈ g4dDenseLaw a q L N tower → ∀ b i,
    g4dRealSize (N*L) tower ≤ i → l.val b i = false
  | .base _,l,hl,b,i,hi => g4d_base_unknown a q N L i hi l hl b
  | .push prior p,l,hl,b,i,hi => by
    let off := g4dRealSize (N*L) prior
    let st := g4dStage (g4dLayerInput (N*L) prior p)
    change l ∈ g4cExtend N (g4cQ st) st.ds st.addr st.K (g4dDenseLaw a q L N prior) at hl
    obtain ⟨old,_,g,_,m,_,rfl⟩ := g4c_extend_member N (g4cQ st) st.ds st.addr st.K _ l hl
    have hh : off+(g4dRows 0 p.ds).length ≤ i := hi
    obtain ⟨hd,he⟩ := g4d_dense_missing p.ds off i hh
    exact g4d_unknown_false p.ds.length (digitAlphabet off) (g4dDenseEntries off p.ds) p.K old g m b i hd he

/-- The exact finite tower theorem specialized to constructed dense GI1-style
rows. Kernel programs are supplied as lower signed DNFs. Their extraction
from clocked oracle machines, fixed-prefix substitution and the asymptotic
existence of all numerical margins remain a separate analytical bridge. -/
theorem g4d_dense_tower_switching (a q L N : Nat) (tower : G4DDenseTower)
    (hp : g4dDenseOK (N*L) tower) (ha : a ≤ q) (hq : q ≤ fixedP a q L) (hmarg : q*L ≤ 2*fixedQ a q L)
    (hqpos : 0 < q) (hB : 0 < fixedQ a q L)
    (hc : 8*a*(g4cBottom (g4dPlan (g4dBuildTower (N*L) tower))).w < q)
    (hbudget : (g4cBottom (g4dPlan (g4dBuildTower (N*L) tower))).den*
      ((g4cBottom (g4dPlan (g4dBuildTower (N*L) tower))).H*((fixedP a q L)^N*
      (8*a*(g4cBottom (g4dPlan (g4dBuildTower (N*L) tower))).w)^((g4cBottom (g4dPlan (g4dBuildTower (N*L) tower))).d+1))) ≤
      (g4cBottom (g4dPlan (g4dBuildTower (N*L) tower))).num*
      (q^(g4cBottom (g4dPlan (g4dBuildTower (N*L) tower))).d*(fixedQ a q L)^N*
      (q-8*a*(g4cBottom (g4dPlan (g4dBuildTower (N*L) tower))).w))) :
    g4cAtParams (g4dDenseLaw a q L N tower) (g4dTopParams tower) := by
  rw [← g4d_build_top (N*L) tower]
  exact g4d_dictionary_switching a q L N (g4dBaseDecode N L) (g4dBuildTower (N*L) tower)
    (g4d_build_ok (N*L) tower hp) ha hq hmarg hqpos hB hc hbudget

#print axioms g4d_find_covered
#print axioms g4d_find_missing
#print axioms g4d_addr_lower
#print axioms g4d_addr_upper
#print axioms g4d_addr_missing
#print axioms g4d_kernel_width
#print axioms g4d_unknown_false
#print axioms g4d_signs_length
#print axioms g4d_alphabet_length
#print axioms g4d_alphabet_slot
#print axioms g4d_encode_covered
#print axioms g4d_alphabet_upper
#print axioms g4d_trim_length
#print axioms g4d_trim_mem
#print axioms g4d_pad_length
#print axioms g4d_pad_roundtrip
#print axioms g4d_pad_member
#print axioms g4d_select_sound
#print axioms g4d_select_complete
#print axioms g4d_keep_length
#print axioms g4d_raw_spec
#print axioms g4d_raw_term
#print axioms g4d_split_width
#print axioms g4d_split_covered
#print axioms g4d_split_eval
#print axioms g4d_encode_lit
#print axioms g4d_encode_conj
#print axioms g4d_no_conflict
#print axioms g4d_no_row
#print axioms g4d_normalize_member
#print axioms g4d_normalize_length
#print axioms g4d_prune_width
#print axioms g4d_prune_roles
#print axioms g4d_prune_covered
#print axioms g4d_raw_conflict
#print axioms g4d_prune_eval
#print axioms g4d_normalize_eval
#print axioms g4d_flat_length_le
#print axioms g4d_translate_size
#print axioms g4d_translate_shape
#print axioms g4d_translate_eval
#print axioms g4d_truth_symbolic
#print axioms g4d_stage_semantics
#print axioms g4d_stage_ok
#print axioms g4d_plan_ok
#print axioms g4d_dictionary_switching
#print axioms g4d_rows_length
#print axioms g4d_rows_cover
#print axioms g4d_number_cover
#print axioms g4d_number_bounds
#print axioms g4d_number_length
#print axioms g4d_number_keys
#print axioms g4d_find_present
#print axioms g4d_dense_address
#print axioms g4d_fit_lookup
#print axioms g4d_dense_B
#print axioms g4d_row_gi1
#print axioms g4d_dense_input_B
#print axioms g4d_dense_lower_value
#print axioms g4d_uniform_sum
#print axioms g4d_uniform_domain
#print axioms g4d_base_address
#print axioms g4d_base_missing
#print axioms g4d_base_unknown
#print axioms g4d_dense_missing
#print axioms g4d_build_top
#print axioms g4d_build_ok
#print axioms g4d_dense_law_unknown
#print axioms g4d_dense_tower_switching

end GlobalSingletonEncoding

/-!
# G5: Exact finite lower-tail bound for independent singleton thinnings

Target: Lean 4.36.0, no explicit imports, no Mathlib, no Real, no division.
G5.1 proof-only revision: target axiom policy is propext / Quot.sound only.
The original kernel log is preserved in history/. This revision is a candidate
until its own compilation and transitive axiom audit pass.

`a` and `b` are the nonnegative integer masses of keep/drop, q = a+b.
For independent rows the total weight is q^N. `rowHistorySum` retains
all stage choices, including choices made after a row has been dropped;
`matrix_pushforward` proves its survival marginal rather than assuming it.
The final switching event is a different obligation (G4); the
conditional finite joint-selection interface is included below.
-/

namespace FiniteIntegerChebyshev

-- Keep the signs in Int: centering and its first moment need subtraction.
def sq (x : Int) : Int := x * x

def retained : List Bool → Int
  | [] => 0
  | false :: xs => retained xs
  | true :: xs => retained xs + 1

/-- Unnormalized weighted sum on all length-N Boolean outcomes. -/
def wsum (a b : Int) : Nat → (List Bool → Int) → Int
  | 0, f => f []
  | n + 1, f =>
    b * wsum a b n (fun xs => f (false :: xs)) +
    a * wsum a b n (fun xs => f (true :: xs))

/-! ## Internal integer identities

All nonlinear steps below use distributivity and associative/commutative
reordering, followed where necessary by linear integer arithmetic. No
additional mathematical assumptions or public definitions are introduced.
-/

private theorem mul_pair (a b c d : Int) :
    (a*b)*(c*d) = (a*c)*(b*d) := by
  simp only [Int.mul_left_comm, Int.mul_comm]

private theorem weighted_add (a b x y u v : Int) :
    b*(x+y) + a*(u+v) = (b*x+a*u) + (b*y+a*v) := by
  simp only [Int.mul_add]
  omega

private theorem weighted_scale (a b c x y : Int) :
    b*(c*x) + a*(c*y) = c*(b*x+a*y) := by
  rw [Int.mul_left_comm b c x, Int.mul_left_comm a c y, Int.mul_add]

private theorem square_shift_identity (x c : Int) :
    (x+c)*(x+c) = x*x + (2*c)*x + c*c := by
  have hc : (2*c)*x = c*x+c*x := by
    rw [Int.mul_assoc]
    omega
  rw [hc]
  simp only [Int.add_mul, Int.mul_add]
  rw [Int.mul_comm x c] <;> omega

private theorem weighted_variance_step (a b Q X : Int) :
    b*(X+(-a)*(-a)*Q) + a*(X+b*b*Q) =
      (a+b)*(X+(a*b)*Q) := by
  simp only [Int.neg_mul_neg, Int.mul_add,
    Int.mul_left_comm, Int.mul_comm] <;> omega

private theorem variance_factor (q Q n a b : Int) :
    q*(Q*n*a*b+(a*b)*Q) = Q*q*(n+1)*a*b := by
  simp only [Int.mul_add, Int.mul_one,
    Int.mul_left_comm, Int.mul_comm] <;> omega

private theorem difference_product (u v : Int) :
    (u-v)*(u+v) = u*u-v*v := by
  simp only [Int.mul_sub, Int.mul_add,
    Int.mul_comm] <;> omega

private theorem sq_nonneg (x : Int) : 0 ≤ sq x := by
  unfold sq
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rwa [he] at h

/-- `wsum` needs equality only on outcomes of the actual sample size. -/
theorem wsum_congr (a b : Int) :
    ∀ (n : Nat) (f g : List Bool → Int),
      (∀ xs, xs.length = n → f xs = g xs) →
      wsum a b n f = wsum a b n g
  | 0, f, g, h => h [] rfl
  | n + 1, f, g, h => by
    have h0 := wsum_congr a b n (fun xs => f (false :: xs))
      (fun xs => g (false :: xs)) (fun xs hx => h _ (by simp [hx]))
    have h1 := wsum_congr a b n (fun xs => f (true :: xs))
      (fun xs => g (true :: xs)) (fun xs hx => h _ (by simp [hx]))
    simp only [wsum, h0, h1]

theorem wsum_mono (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ (n : Nat) (f g : List Bool → Int),
      (∀ xs, xs.length = n → f xs ≤ g xs) →
      wsum a b n f ≤ wsum a b n g
  | 0, f, g, h => h [] rfl
  | n + 1, f, g, h => by
    have h0 := wsum_mono a b ha hb n (fun xs => f (false :: xs))
      (fun xs => g (false :: xs)) (fun xs hx => h _ (by simp [hx]))
    have h1 := wsum_mono a b ha hb n (fun xs => f (true :: xs))
      (fun xs => g (true :: xs)) (fun xs hx => h _ (by simp [hx]))
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left h0 hb)
      (Int.mul_le_mul_of_nonneg_left h1 ha)

theorem wsum_const (a b c : Int) :
    ∀ n : Nat, wsum a b n (fun _ => c) = c * (a + b)^n
  | 0 => by simp [wsum]
  | n + 1 => by
    simp only [wsum, wsum_const a b c n, Int.pow_succ]
    rw [← Int.add_mul, Int.add_comm b a]
    simp only [Int.mul_left_comm, Int.mul_comm]

theorem wsum_total (a b : Int) (n : Nat) :
    wsum a b n (fun _ => 1) = (a + b)^n := by
  rw [wsum_const, Int.one_mul]

theorem wsum_add (a b : Int) :
    ∀ (n : Nat) (f g : List Bool → Int),
      wsum a b n (fun xs => f xs + g xs) = wsum a b n f + wsum a b n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [wsum]
    rw [wsum_add a b n (fun xs => f (false :: xs)) (fun xs => g (false :: xs)),
        wsum_add a b n (fun xs => f (true :: xs)) (fun xs => g (true :: xs))]
    exact weighted_add a b _ _ _ _

theorem wsum_scale (a b c : Int) :
    ∀ (n : Nat) (f : List Bool → Int),
      wsum a b n (fun xs => c * f xs) = c * wsum a b n f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [wsum]
    rw [wsum_scale a b c n (fun xs => f (false :: xs)),
        wsum_scale a b c n (fun xs => f (true :: xs))]
    exact weighted_scale a b c _ _

private theorem wsum_shift (a b c : Int) (n : Nat) (f : List Bool → Int) :
    wsum a b n (fun xs => f xs + c) = wsum a b n f + c * (a + b)^n := by
  rw [wsum_add a b n f (fun _ => c), wsum_const]

private theorem wsum_square_shift (a b c : Int) (n : Nat) (f : List Bool → Int) :
    wsum a b n (fun xs => sq (f xs + c)) =
      wsum a b n (fun xs => sq (f xs)) + (2*c) * wsum a b n f + sq c * (a+b)^n := by
  have h := wsum_congr a b n (fun xs => sq (f xs + c))
    (fun xs => (sq (f xs) + (2*c)*f xs) + sq c) (by
      intro xs _
      exact square_shift_identity (f xs) c)
  rw [h, wsum_shift, wsum_add a b n (fun xs => sq (f xs)) (fun xs => (2*c)*f xs), wsum_scale]

/-- Sum of centered increments: +b on keep, -a on drop. -/
def centered (a b : Int) : List Bool → Int
  | [] => 0
  | false :: xs => centered a b xs + (-a)
  | true :: xs => centered a b xs + b

theorem centered_eq (a b : Int) : ∀ xs : List Bool,
    centered a b xs = (a+b)*retained xs - (xs.length : Int)*a
  | [] => by simp [centered, retained]
  | x :: xs => by
    have hlen : ((x :: xs).length : Int) = (xs.length : Int) + 1 := by
      simp [List.length_cons]
    cases x <;> simp only [centered, retained, centered_eq a b xs, hlen,
      Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] <;> omega

/-- The expectation of the centered sum is exactly zero, without normalization. -/
theorem centered_first (a b : Int) :
    ∀ n : Nat, wsum a b n (centered a b) = 0
  | 0 => rfl
  | n + 1 => by
    change b * wsum a b n (fun xs => centered a b xs + (-a)) +
      a * wsum a b n (fun xs => centered a b xs + b) = 0
    rw [wsum_shift a b (-a) n (centered a b), wsum_shift a b b n (centered a b),
      centered_first a b n]
    simp only [Int.zero_add, Int.mul_neg,
      Int.mul_left_comm, Int.mul_comm] <;> omega

/-- Exact first moment: q ∑ W R = N a q^N. -/
theorem first_moment (a b : Int) (n : Nat) :
    (a+b) * wsum a b n retained = (n : Int)*a*(a+b)^n := by
  have h := wsum_congr a b n (centered a b)
    (fun xs => (a+b)*retained xs + (-((n : Int)*a))) (by
      intro xs hx
      rw [centered_eq, hx] <;> omega)
  rw [centered_first, wsum_shift, wsum_scale] at h
  simp only [Int.neg_mul] at h
  omega

/-- Exact second centered moment: q^N N a b. -/
theorem centered_second (a b : Int) :
    ∀ n : Nat, wsum a b n (fun xs => sq (centered a b xs)) =
      (a+b)^n * (n : Int) * a * b
  | 0 => by simp [wsum, centered, sq]
  | n + 1 => by
    change b * wsum a b n (fun xs => sq (centered a b xs + (-a))) +
      a * wsum a b n (fun xs => sq (centered a b xs + b)) =
      (a+b)^(n+1) * ((n+1 : Nat) : Int) * a * b
    rw [wsum_square_shift a b (-a) n (centered a b),
      wsum_square_shift a b b n (centered a b), centered_first a b n, centered_second a b n]
    have hn : ((n+1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [Int.pow_succ, hn]
    simp only [Int.mul_zero, Int.add_zero, sq]
    calc
      _ = (a+b)*((a+b)^n*(n : Int)*a*b+(a*b)*(a+b)^n) :=
        weighted_variance_step a b ((a+b)^n) ((a+b)^n*(n : Int)*a*b)
      _ = _ := variance_factor (a+b) ((a+b)^n) (n : Int) a b

/-- The exact identity in the v5.1 manuscript, with q=a+b. -/
theorem second_moment (a b : Int) (n : Nat) :
    wsum a b n (fun xs => sq ((a+b)*retained xs - (n : Int)*a)) =
      (a+b)^n * (n : Int) * a * b := by
  calc
    _ = wsum a b n (fun xs => sq (centered a b xs)) := by
      apply wsum_congr
      intro xs hx
      rw [centered_eq, hx]
    _ = _ := centered_second a b n

/-- Strict lower-tail event, with no rounding and no division. -/
def tooSmall (a b : Int) (n : Nat) (xs : List Bool) : Bool :=
  decide (2*((a+b)*retained xs) < (n : Int)*a)

def indicator (e : Bool) : Int := if e then 1 else 0

def badMass (a b : Int) (n : Nat) : Int :=
  wsum a b n (fun xs => indicator (tooSmall a b n xs))

/-- Pointwise comparison underlying Chebyshev/Markov. -/
private theorem tail_pointwise (a b : Int) (n : Nat) (ha : 0 ≤ a) (xs : List Bool) :
    sq ((n : Int)*a) * indicator (tooSmall a b n xs) ≤
      4 * sq ((a+b)*retained xs - (n : Int)*a) := by
  let m : Int := (n : Int)*a
  let z : Int := (a+b)*retained xs - m
  have hn : 0 ≤ (n : Int) := by omega
  have hm : 0 ≤ m := Int.mul_nonneg hn ha
  change sq m * indicator (decide (2*((a+b)*retained xs) < m)) ≤ 4 * sq z
  by_cases h : 2*((a+b)*retained xs) < m
  · have hd : m ≤ -2*z := by dsimp [z]; omega
    have hx : 0 ≤ -2*z - m := by omega
    have hy : 0 ≤ -2*z + m := by omega
    have hp := Int.mul_nonneg hx hy
    have he : (-2*z-m)*(-2*z+m) = 4*sq z - sq m := by
      unfold sq
      calc
        _ = (-2*z)*(-2*z) - m*m := difference_product (-2*z) m
        _ = ((-2 : Int)*(-2))*(z*z) - m*m := by
          rw [mul_pair (-2) z (-2) z]
        _ = _ := by rfl
    rw [he] at hp
    simp [h, indicator] <;> omega
  · have hz := sq_nonneg z
    simp [h, indicator] <;> omega

/-- Exact scaled Chebyshev: (Na)^2 W_bad ≤ 4 q^N N a b. -/
theorem chebyshev_scaled (a b : Int) (n : Nat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sq ((n : Int)*a) * badMass a b n ≤ 4*(a+b)^n*(n : Int)*a*b := by
  have h := wsum_mono a b ha hb n
    (fun xs => sq ((n : Int)*a) * indicator (tooSmall a b n xs))
    (fun xs => 4 * sq ((a+b)*retained xs - (n : Int)*a))
    (fun xs _ => tail_pointwise a b n ha xs)
  rw [wsum_scale a b (sq ((n : Int)*a)) n (fun xs => indicator (tooSmall a b n xs)),
      wsum_scale a b 4 n (fun xs => sq ((a+b)*retained xs - (n : Int)*a)),
      second_moment] at h
  change sq ((n : Int)*a) * badMass a b n ≤ _
  have he : 4*((a+b)^n*(n : Int)*a*b) = 4*(a+b)^n*(n : Int)*a*b := by
    simp only [Int.mul_assoc]
  rw [he] at h
  exact h

private theorem cancel_le_left (c x y : Int) (hc : 0 < c) (h : c*x ≤ c*y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have ht := Int.mul_lt_mul_of_pos_left (show y < x by omega) hc
    omega

private theorem power_pos (q : Int) (hq : 0 < q) : ∀ n : Nat, 0 < q^n
  | 0 => by simp
  | n+1 => by rw [Int.pow_succ]; exact Int.mul_pos (power_pos q hq n) hq

/-- Cancellation form: Na W_bad ≤ 4 q^N (q-a). -/
theorem chebyshev_cancelled (a b : Int) (n : Nat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 < (n : Int)*a) :
    ((n : Int)*a) * badMass a b n ≤ 4*(a+b)^n*b := by
  let m : Int := (n : Int)*a
  have h := chebyshev_scaled a b n ha hb
  change m * badMass a b n ≤ 4*(a+b)^n*b
  apply cancel_le_left m _ _ hm
  have he1 : m*(m*badMass a b n) = sq m * badMass a b n :=
    (Int.mul_assoc m m (badMass a b n)).symm
  have he2 : m*(4*(a+b)^n*b) = 4*(a+b)^n*(n : Int)*a*b := by
    dsimp only [m]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [he1, he2]
  exact h

/-- Strict quarter-budget conclusion used in v5.1 §5. -/
theorem bad_mass_lt_quarter (a b : Int) (n : Nat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 < a+b) (hmean : 16*(a+b) < (n : Int)*a) :
    4 * badMass a b n < (a+b)^n := by
  let m : Int := (n : Int)*a
  let Q : Int := (a+b)^n
  let B : Int := badMass a b n
  have hm : 0 < m := by dsimp [m]; omega
  have hQ : 0 < Q := power_pos (a+b) hq n
  have hm16 : 16*b < m := by dsimp [m]; omega
  have hc : m*B ≤ 4*Q*b := chebyshev_cancelled a b n ha hb hm
  change 4*B < Q
  by_cases hf : 4*B < Q
  · exact hf
  · have h1 := Int.mul_le_mul_of_nonneg_left (show Q ≤ 4*B by omega) (show 0 ≤ m by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left hc (show (0 : Int) ≤ 4 by decide)
    have h3 := Int.mul_lt_mul_of_pos_left hm16 hQ
    have e1 : m*(4*B) = 4*(m*B) := Int.mul_left_comm m 4 B
    have e2 : 4*(4*Q*b) = Q*(16*b) := by
      calc
        _ = (4*4)*(Q*b) := by simp only [Int.mul_assoc]
        _ = 16*(Q*b) := by rfl
        _ = _ := Int.mul_left_comm 16 Q b
    have e3 : m*Q = Q*m := Int.mul_comm m Q
    rw [e1, e3] at h1
    rw [e2] at h2
    omega

/-! ## Multiple independent thinnings: exact pushforward of full histories -/
structure Stage where
  keep : Int
  drop : Int

def stagesOK (ss : List Stage) : Prop :=
  ∀ s, s ∈ ss → 0 ≤ s.keep ∧ 0 ≤ s.drop

def stageKeep : List Stage → Int
  | [] => 1
  | s :: ss => s.keep * stageKeep ss

def stageTotal : List Stage → Int
  | [] => 1
  | s :: ss => (s.keep+s.drop) * stageTotal ss

def keepAll : List Bool → Bool
  | [] => true
  | false :: _ => false
  | true :: xs => keepAll xs

/-- No early abort: all independent stage outcomes are represented. -/
def rowHistorySum : List Stage → (List Bool → Int) → Int
  | [], f => f []
  | s :: ss, f =>
    s.drop * rowHistorySum ss (fun xs => f (false :: xs)) +
    s.keep * rowHistorySum ss (fun xs => f (true :: xs))

theorem rowHistory_const (c : Int) : ∀ ss : List Stage,
    rowHistorySum ss (fun _ => c) = stageTotal ss * c
  | [] => by simp [rowHistorySum, stageTotal]
  | s :: ss => by
    simp only [rowHistorySum, rowHistory_const c ss, stageTotal]
    rw [← Int.add_mul, Int.add_comm s.drop s.keep]
    simp only [Int.mul_left_comm, Int.mul_comm]

theorem rowHistory_pushforward (f : Bool → Int) : ∀ ss : List Stage,
    rowHistorySum ss (fun xs => f (keepAll xs)) =
      (stageTotal ss - stageKeep ss)*f false + stageKeep ss*f true
  | [] => by simp [rowHistorySum, stageTotal, stageKeep, keepAll]
  | s :: ss => by
    change s.drop * rowHistorySum ss (fun _ => f false) +
      s.keep * rowHistorySum ss (fun xs => f (keepAll xs)) = _
    rw [rowHistory_const, rowHistory_pushforward f ss]
    simp only [stageTotal, stageKeep, Int.mul_add,
      Int.mul_sub, Int.mul_left_comm, Int.mul_comm] <;> omega

theorem stageMass_bounds : ∀ ss : List Stage, stagesOK ss →
    0 ≤ stageKeep ss ∧ stageKeep ss ≤ stageTotal ss
  | [], _ => ⟨by decide, by decide⟩
  | s :: ss, h => by
    have hs := h s (by simp)
    have ht : stagesOK ss := by
      intro t ht
      exact h t (List.mem_cons_of_mem s ht)
    have ih := stageMass_bounds ss ht
    have hT : 0 ≤ stageTotal ss := by omega
    constructor
    · exact Int.mul_nonneg hs.1 ih.1
    · change s.keep * stageKeep ss ≤ (s.keep+s.drop) * stageTotal ss
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left ih.2 hs.1)
        (Int.mul_le_mul_of_nonneg_right (by omega) hT)

/-- Explicit full stage histories for N independent rows. -/
def matrixSum (ss : List Stage) : Nat → (List (List Bool) → Int) → Int
  | 0, f => f []
  | n+1, f => rowHistorySum ss (fun row => matrixSum ss n (fun rows => f (row :: rows)))

def survivals (rows : List (List Bool)) : List Bool := rows.map keepAll

/-- Exact marginal of all histories, for EVERY function of the survival vector. -/
theorem matrix_pushforward (ss : List Stage) : ∀ (n : Nat) (f : List Bool → Int),
    matrixSum ss n (fun rows => f (survivals rows)) =
      wsum (stageKeep ss) (stageTotal ss-stageKeep ss) n f
  | 0, f => rfl
  | n+1, f => by
    let a := stageKeep ss
    let b := stageTotal ss - stageKeep ss
    change rowHistorySum ss (fun row => matrixSum ss n
      (fun rows => f (keepAll row :: survivals rows))) = wsum a b (n+1) f
    have hfun : (fun row => matrixSum ss n (fun rows => f (keepAll row :: survivals rows))) =
        (fun row => wsum a b n (fun xs => f (keepAll row :: xs))) := by
      funext row
      exact matrix_pushforward ss n (fun xs => f (keepAll row :: xs))
    rw [hfun, rowHistory_pushforward (fun k => wsum a b n (fun xs => f (k :: xs))) ss] <;> rfl

/-- G5 at full history grain: bad mass < one quarter of all history mass. -/
theorem staged_bad_mass_lt_quarter (ss : List Stage) (n : Nat) (hok : stagesOK ss)
    (hq : 0 < stageTotal ss) (hmean : 16*stageTotal ss < (n : Int)*stageKeep ss) :
    4 * matrixSum ss n (fun rows => indicator (tooSmall (stageKeep ss)
      (stageTotal ss-stageKeep ss) n (survivals rows))) < stageTotal ss ^ n := by
  let a := stageKeep ss
  let b := stageTotal ss-stageKeep ss
  have hs := stageMass_bounds ss hok
  have ha : 0 ≤ a := hs.1
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hqeq : a+b = stageTotal ss := by dsimp [a,b]; omega
  have hq' : 0 < a+b := by rw [hqeq]; exact hq
  have hm' : 16*(a+b) < (n : Int)*a := by rw [hqeq]; exact hmean
  have h := bad_mass_lt_quarter a b n ha hb hq' hm'
  rw [hqeq] at h
  rw [matrix_pushforward ss n (fun xs => indicator (tooSmall a b n xs))]
  exact h

/-! ## G6 interface: independent marker outcomes and joint selection

The switching-failure mass is an explicit INPUT. This proves a witness
from that bound and G5, not the switching bound itself (G4).
Marker addresses, including base-row addresses, are the `extra` outcome.
The full switching event can inspect every thinning choice and marker.
-/

theorem rowHistory_mono : ∀ (ss : List Stage) (f g : List Bool → Int),
    stagesOK ss → (∀ xs, f xs ≤ g xs) → rowHistorySum ss f ≤ rowHistorySum ss g
  | [], f, g, _, h => h []
  | s :: ss, f, g, hok, h => by
    have hs := hok s (by simp)
    have ht : stagesOK ss := fun t ht => hok t (List.mem_cons_of_mem s ht)
    have h0 := rowHistory_mono ss (fun xs => f (false :: xs))
      (fun xs => g (false :: xs)) ht (fun xs => h (false :: xs))
    have h1 := rowHistory_mono ss (fun xs => f (true :: xs))
      (fun xs => g (true :: xs)) ht (fun xs => h (true :: xs))
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left h0 hs.2)
      (Int.mul_le_mul_of_nonneg_left h1 hs.1)

theorem rowHistory_add : ∀ (ss : List Stage) (f g : List Bool → Int),
    rowHistorySum ss (fun xs => f xs + g xs) = rowHistorySum ss f + rowHistorySum ss g
  | [], _, _ => rfl
  | s :: ss, f, g => by
    simp only [rowHistorySum]
    rw [rowHistory_add ss (fun xs => f (false :: xs)) (fun xs => g (false :: xs)),
      rowHistory_add ss (fun xs => f (true :: xs)) (fun xs => g (true :: xs))]
    exact weighted_add s.keep s.drop _ _ _ _

theorem matrix_mono (ss : List Stage) (hok : stagesOK ss) :
    ∀ (n : Nat) (f g : List (List Bool) → Int),
      (∀ rows, f rows ≤ g rows) → matrixSum ss n f ≤ matrixSum ss n g
  | 0, f, g, h => h []
  | n+1, f, g, h => by
    apply rowHistory_mono ss _ _ hok
    intro row
    exact matrix_mono ss hok n _ _ (fun rows => h (row :: rows))

theorem matrix_add (ss : List Stage) :
    ∀ (n : Nat) (f g : List (List Bool) → Int),
      matrixSum ss n (fun rows => f rows + g rows) = matrixSum ss n f + matrixSum ss n g
  | 0, _, _ => rfl
  | n+1, f, g => by
    change rowHistorySum ss (fun row => matrixSum ss n (fun rows => f (row :: rows) + g (row :: rows))) = _
    have h : (fun row => matrixSum ss n (fun rows => f (row :: rows) + g (row :: rows))) =
        (fun row => matrixSum ss n (fun rows => f (row :: rows)) +
          matrixSum ss n (fun rows => g (row :: rows))) := by
      funext row
      exact matrix_add ss n _ _
    rw [h, rowHistory_add] <;> rfl

private theorem positive_split (c d x y : Int) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : 0 < c*x+d*y) : 0 < x ∨ 0 < y := by
  by_cases hx : 0 < x
  · exact Or.inl hx
  · by_cases hy : 0 < y
    · exact Or.inr hy
    · have h1 := Int.mul_le_mul_of_nonneg_left (show x ≤ 0 by omega) hc
      have h2 := Int.mul_le_mul_of_nonneg_left (show y ≤ 0 by omega) hd
      simp only [Int.mul_zero] at h1 h2
      omega

/-- Positive weighted mass supplies a constructive witness of the correct length. -/
theorem rowHistory_pos_exists : ∀ (ss : List Stage) (f : List Bool → Int),
    stagesOK ss → 0 < rowHistorySum ss f → ∃ xs, xs.length = ss.length ∧ 0 < f xs
  | [], f, _, h => ⟨[], rfl, h⟩
  | s :: ss, f, hok, h => by
    have hs := hok s (by simp)
    have ht : stagesOK ss := fun t ht => hok t (List.mem_cons_of_mem s ht)
    change 0 < s.drop * rowHistorySum ss (fun xs => f (false :: xs)) +
      s.keep * rowHistorySum ss (fun xs => f (true :: xs)) at h
    cases positive_split _ _ _ _ hs.2 hs.1 h with
    | inl h0 =>
      obtain ⟨xs, hl, hp⟩ := rowHistory_pos_exists ss (fun xs => f (false :: xs)) ht h0
      exact ⟨false :: xs, by simp [hl], hp⟩
    | inr h1 =>
      obtain ⟨xs, hl, hp⟩ := rowHistory_pos_exists ss (fun xs => f (true :: xs)) ht h1
      exact ⟨true :: xs, by simp [hl], hp⟩

def validMatrix (ss : List Stage) (n : Nat) (rows : List (List Bool)) : Prop :=
  rows.length = n ∧ ∀ row, row ∈ rows → row.length = ss.length

theorem matrix_pos_exists (ss : List Stage) (hok : stagesOK ss) :
    ∀ (n : Nat) (f : List (List Bool) → Int),
      0 < matrixSum ss n f → ∃ rows, validMatrix ss n rows ∧ 0 < f rows
  | 0, f, h => ⟨[], by simp [validMatrix], h⟩
  | n+1, f, h => by
    obtain ⟨row, hrow, hp⟩ := rowHistory_pos_exists ss
      (fun row => matrixSum ss n (fun rows => f (row :: rows))) hok h
    obtain ⟨rows, hv, hp'⟩ := matrix_pos_exists ss hok n (fun rows => f (row :: rows)) hp
    refine ⟨row :: rows, ⟨by simp [hv.1], ?_⟩, hp'⟩
    intro r hr
    rcases List.mem_cons.mp hr with he | ht
    · rw [he]; exact hrow
    · exact hv.2 r ht

/-- An additional independent finite outcome, e.g. all marker addresses. -/
def extraSum {α : Type} (weight : α → Int) : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => weight x * f x + extraSum weight xs f

def extraTotal {α : Type} (xs : List α) (weight : α → Int) : Int :=
  extraSum weight xs (fun _ => 1)

theorem extra_const {α : Type} (weight : α → Int) (c : Int) : ∀ xs : List α,
    extraSum weight xs (fun _ => c) = extraTotal xs weight*c
  | [] => by simp [extraSum, extraTotal]
  | x :: xs => by
    simp only [extraTotal, extraSum]
    have ih := extra_const weight c xs
    unfold extraTotal at ih
    rw [ih]
    rw [Int.mul_one, ← Int.add_mul]

theorem extra_add {α : Type} (weight : α → Int) (f g : α → Int) : ∀ xs : List α,
    extraSum weight xs (fun x => f x + g x) = extraSum weight xs f + extraSum weight xs g
  | [] => by simp [extraSum]
  | x :: xs => by
    simp only [extraSum, extra_add weight f g xs, Int.mul_add] <;> omega

theorem extra_mono {α : Type} (weight : α → Int) (hw : ∀ x, 0 ≤ weight x)
    (f g : α → Int) (h : ∀ x, f x ≤ g x) : ∀ xs : List α,
    extraSum weight xs f ≤ extraSum weight xs g
  | [] => Int.le_refl 0
  | x :: xs => Int.add_le_add (Int.mul_le_mul_of_nonneg_left (h x) (hw x))
    (extra_mono weight hw f g h xs)

theorem extra_pos_exists {α : Type} (weight : α → Int) (hw : ∀ x, 0 ≤ weight x)
    (f : α → Int) : ∀ xs : List α,
    0 < extraSum weight xs f → ∃ x, x ∈ xs ∧ 0 < f x
  | [], h => by simp [extraSum] at h
  | x :: xs, h => by
    change 0 < weight x * f x + extraSum weight xs f at h
    have h' : 0 < weight x * f x + 1 * extraSum weight xs f := by simpa using h
    cases positive_split _ _ _ _ (hw x) (by decide : (0 : Int) ≤ 1) h' with
    | inl hx => exact ⟨x, List.Mem.head xs, hx⟩
    | inr ht =>
      obtain ⟨y, hy, hp⟩ := extra_pos_exists weight hw f xs ht
      exact ⟨y, List.mem_cons_of_mem x hy, hp⟩

def jointSum {α : Type} (ss : List Stage) (n : Nat) (xs : List α) (weight : α → Int)
    (f : α → List (List Bool) → Int) : Int :=
  extraSum weight xs (fun x => matrixSum ss n (f x))

theorem joint_total {α : Type} (ss : List Stage) (n : Nat) (xs : List α) (weight : α → Int) :
    jointSum ss n xs weight (fun _ _ => 1) = extraTotal xs weight * stageTotal ss ^ n := by
  have ht : matrixSum ss n (fun _ => 1) = stageTotal ss ^ n := by
    have hp := matrix_pushforward ss n (fun _ => 1)
    rw [wsum_total] at hp
    have he : stageKeep ss + (stageTotal ss - stageKeep ss) = stageTotal ss := by omega
    rw [he] at hp
    exact hp
  unfold jointSum
  simp only [ht, extra_const]

theorem joint_add {α : Type} (ss : List Stage) (n : Nat) (xs : List α) (weight : α → Int)
    (f g : α → List (List Bool) → Int) :
    jointSum ss n xs weight (fun x rows => f x rows + g x rows) =
      jointSum ss n xs weight f + jointSum ss n xs weight g := by
  unfold jointSum
  simp only [matrix_add, extra_add]

theorem joint_mono {α : Type} (ss : List Stage) (n : Nat) (xs : List α) (weight : α → Int)
    (hok : stagesOK ss) (hw : ∀ x, 0 ≤ weight x)
    (f g : α → List (List Bool) → Int) (h : ∀ x rows, f x rows ≤ g x rows) :
    jointSum ss n xs weight f ≤ jointSum ss n xs weight g := by
  apply extra_mono weight hw
  intro x
  exact matrix_mono ss hok n (f x) (g x) (h x)

def smallHistory (ss : List Stage) (n : Nat) (rows : List (List Bool)) : Bool :=
  tooSmall (stageKeep ss) (stageTotal ss - stageKeep ss) n (survivals rows)

theorem joint_small_lt_quarter {α : Type} (ss : List Stage) (n : Nat) (xs : List α)
    (weight : α → Int) (hok : stagesOK ss) (hq : 0 < stageTotal ss)
    (hmean : 16*stageTotal ss < (n : Int)*stageKeep ss) (hz : 0 < extraTotal xs weight) :
    4 * jointSum ss n xs weight (fun _ rows => indicator (smallHistory ss n rows)) <
      extraTotal xs weight * stageTotal ss ^ n := by
  let C := matrixSum ss n (fun rows => indicator (smallHistory ss n rows))
  have hc : 4*C < stageTotal ss ^ n := staged_bad_mass_lt_quarter ss n hok hq hmean
  have hm := Int.mul_lt_mul_of_pos_left hc hz
  change 4 * extraSum weight xs (fun _ => C) < _
  rw [extra_const]
  have he : 4*(extraTotal xs weight*C) = extraTotal xs weight*(4*C) :=
    Int.mul_left_comm 4 (extraTotal xs weight) C
  rw [he]
  exact hm

/-- Finite G6 selection interface. `hswitch` MUST be discharged by G4.
    Conclusion includes the exact sampling shape and both successful events. -/
theorem joint_good_exists {α : Type} (ss : List Stage) (n : Nat) (xs : List α)
    (weight : α → Int) (badSwitch : α → List (List Bool) → Bool)
    (hok : stagesOK ss) (hw : ∀ x, 0 ≤ weight x)
    (hq : 0 < stageTotal ss) (hz : 0 < extraTotal xs weight)
    (hmean : 16*stageTotal ss < (n : Int)*stageKeep ss)
    (hswitch : 4 * jointSum ss n xs weight (fun x rows => indicator (badSwitch x rows)) <
      extraTotal xs weight * stageTotal ss ^ n) :
    ∃ x, x ∈ xs ∧ ∃ rows, validMatrix ss n rows ∧
      badSwitch x rows = false ∧ smallHistory ss n rows = false := by
  let good : α → List (List Bool) → Int :=
    fun x rows => indicator (!(badSwitch x rows || smallHistory ss n rows))
  let bad1 : α → List (List Bool) → Int := fun x rows => indicator (badSwitch x rows)
  let bad2 : α → List (List Bool) → Int := fun _ rows => indicator (smallHistory ss n rows)
  have hp : ∀ x rows, (1 : Int) ≤ good x rows + bad1 x rows + bad2 x rows := by
    intro x rows
    cases h1 : badSwitch x rows <;> cases h2 : smallHistory ss n rows <;>
      simp only [good, bad1, bad2, h1, h2, indicator] <;> decide
  have h := joint_mono ss n xs weight hok hw (fun _ _ => 1)
    (fun x rows => (good x rows + bad1 x rows) + bad2 x rows) hp
  rw [joint_total, joint_add ss n xs weight (fun x rows => good x rows + bad1 x rows) bad2,
    joint_add ss n xs weight good bad1] at h
  have hb2 : 4*jointSum ss n xs weight bad2 < extraTotal xs weight * stageTotal ss ^ n :=
    joint_small_lt_quarter ss n xs weight hok hq hmean hz
  have ht : 0 < extraTotal xs weight * stageTotal ss ^ n :=
    Int.mul_pos hz (power_pos (stageTotal ss) hq n)
  have hb1 : 4*jointSum ss n xs weight bad1 < extraTotal xs weight * stageTotal ss ^ n := hswitch
  have hg : 0 < jointSum ss n xs weight good := by omega
  obtain ⟨x, hx, hxp⟩ := extra_pos_exists weight hw (fun x => matrixSum ss n (good x)) xs hg
  obtain ⟨rows, hv, hp'⟩ := matrix_pos_exists ss hok n (good x) hxp
  refine ⟨x, hx, rows, hv, ?_⟩
  cases h1 : badSwitch x rows <;> cases h2 : smallHistory ss n rows <;>
    simp [good, indicator, h1, h2] at hp' ⊢

/-- Not-small gives an exact integer lower bound on the residual dimension. -/
theorem not_small_bound (a b : Int) (n : Nat) (xs : List Bool)
    (h : tooSmall a b n xs = false) : (n : Int)*a ≤ 2*((a+b)*retained xs) := by
  by_cases ht : 2*((a+b)*retained xs) < (n : Int)*a
  · simp [tooSmall, ht] at h
  · omega

/-- G6 gap: the required integer degree D is strictly below the residual dimension.
    The quantitative input is 2qD < Na, NOT a pre-assumed gap D < R. -/
theorem degree_gap (a b D : Int) (n : Nat) (xs : List Bool)
    (hq : 0 < a+b) (hgap : 2*((a+b)*D) < (n : Int)*a)
    (hgood : tooSmall a b n xs = false) : D < retained xs := by
  have hlarge := not_small_bound a b n xs hgood
  by_cases h : D < retained xs
  · exact h
  · have hle : retained xs ≤ D := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ a+b by omega)
    omega

/-- Final selection contract with the strict degree gap derived from G5.
    The only probability bound still supplied is switching failure (G4). -/
theorem joint_good_with_gap {α : Type} (ss : List Stage) (n : Nat) (xs : List α)
    (weight : α → Int) (badSwitch : α → List (List Bool) → Bool) (D : Int)
    (hok : stagesOK ss) (hw : ∀ x, 0 ≤ weight x)
    (hq : 0 < stageTotal ss) (hz : 0 < extraTotal xs weight)
    (hmean : 16*stageTotal ss < (n : Int)*stageKeep ss)
    (hgap : 2*(stageTotal ss*D) < (n : Int)*stageKeep ss)
    (hswitch : 4 * jointSum ss n xs weight (fun x rows => indicator (badSwitch x rows)) <
      extraTotal xs weight * stageTotal ss ^ n) :
    ∃ x, x ∈ xs ∧ ∃ rows, validMatrix ss n rows ∧
      badSwitch x rows = false ∧ smallHistory ss n rows = false ∧ D < retained (survivals rows) := by
  obtain ⟨x, hx, rows, hv, hs, hg⟩ :=
    joint_good_exists ss n xs weight badSwitch hok hw hq hz hmean hswitch
  let a := stageKeep ss
  let b := stageTotal ss - stageKeep ss
  have he : a+b = stageTotal ss := by dsimp [a,b]; omega
  have hp : 0 < a+b := by rw [he]; exact hq
  have hm : 2*((a+b)*D) < (n : Int)*a := by rw [he]; exact hgap
  exact ⟨x, hx, rows, hv, hs, hg, degree_gap a b D n (survivals rows) hp hm hg⟩

#print axioms mul_pair
#print axioms weighted_add
#print axioms weighted_scale
#print axioms square_shift_identity
#print axioms weighted_variance_step
#print axioms variance_factor
#print axioms difference_product
#print axioms sq_nonneg
#print axioms wsum_shift
#print axioms wsum_square_shift
#print axioms tail_pointwise
#print axioms cancel_le_left
#print axioms power_pos
#print axioms positive_split

end FiniteIntegerChebyshev

-- Audit requests to the kernel; no precomputed success claims.
#print axioms FiniteIntegerChebyshev.wsum_congr
#print axioms FiniteIntegerChebyshev.wsum_mono
#print axioms FiniteIntegerChebyshev.wsum_const
#print axioms FiniteIntegerChebyshev.wsum_total
#print axioms FiniteIntegerChebyshev.wsum_add
#print axioms FiniteIntegerChebyshev.wsum_scale
#print axioms FiniteIntegerChebyshev.centered_eq
#print axioms FiniteIntegerChebyshev.centered_first
#print axioms FiniteIntegerChebyshev.first_moment
#print axioms FiniteIntegerChebyshev.centered_second
#print axioms FiniteIntegerChebyshev.second_moment
#print axioms FiniteIntegerChebyshev.chebyshev_scaled
#print axioms FiniteIntegerChebyshev.chebyshev_cancelled
#print axioms FiniteIntegerChebyshev.bad_mass_lt_quarter
#print axioms FiniteIntegerChebyshev.rowHistory_const
#print axioms FiniteIntegerChebyshev.rowHistory_pushforward
#print axioms FiniteIntegerChebyshev.stageMass_bounds
#print axioms FiniteIntegerChebyshev.matrix_pushforward
#print axioms FiniteIntegerChebyshev.staged_bad_mass_lt_quarter
#print axioms FiniteIntegerChebyshev.rowHistory_mono
#print axioms FiniteIntegerChebyshev.rowHistory_add
#print axioms FiniteIntegerChebyshev.matrix_mono
#print axioms FiniteIntegerChebyshev.matrix_add
#print axioms FiniteIntegerChebyshev.rowHistory_pos_exists
#print axioms FiniteIntegerChebyshev.matrix_pos_exists
#print axioms FiniteIntegerChebyshev.extra_const
#print axioms FiniteIntegerChebyshev.extra_add
#print axioms FiniteIntegerChebyshev.extra_mono
#print axioms FiniteIntegerChebyshev.extra_pos_exists
#print axioms FiniteIntegerChebyshev.joint_total
#print axioms FiniteIntegerChebyshev.joint_add
#print axioms FiniteIntegerChebyshev.joint_mono
#print axioms FiniteIntegerChebyshev.joint_small_lt_quarter
#print axioms FiniteIntegerChebyshev.joint_good_exists
#print axioms FiniteIntegerChebyshev.not_small_bound
#print axioms FiniteIntegerChebyshev.degree_gap
#print axioms FiniteIntegerChebyshev.joint_good_with_gap

/-! ## G5.2: witnesses in the positive-weight support

Additive extension of the verified G5.1 source. No earlier definition or
proof is changed. The atom weights mirror the branches of rowHistorySum,
matrixSum and extraSum. Malformed histories have weight zero. An extra
list may repeat values; the joint weight is the weight of one occurrence,
not the aggregate weight of all equal occurrences. Membership is explicit.
The switching estimate remains a hypothesis to be discharged by G4.
-/
namespace FiniteIntegerChebyshev

/-- Weight of a complete row history; a history of the wrong length has weight zero. -/
def rowAtomWeight : List Stage → List Bool → Int
  | [], [] => 1
  | s :: ss, false :: xs => s.drop * rowAtomWeight ss xs
  | s :: ss, true :: xs => s.keep * rowAtomWeight ss xs
  | _, _ => 0

/-- Weight of exactly n independent row histories; malformed matrices have weight zero. -/
def matrixAtomWeight (ss : List Stage) : Nat → List (List Bool) → Int
  | 0, [] => 1
  | n+1, row :: rows => rowAtomWeight ss row * matrixAtomWeight ss n rows
  | _, _ => 0

/-- Weight of a single extra-outcome occurrence and a full matrix history. -/
def jointAtomWeight {α : Type} (ss : List Stage) (n : Nat)
    (weight : α → Int) (x : α) (rows : List (List Bool)) : Int :=
  weight x * matrixAtomWeight ss n rows

/-- A positive weighted contribution has positive weight and payoff when the weight is nonnegative. -/
private theorem positive_contribution_factors (c x : Int) (hc : 0 ≤ c)
    (h : 0 < c*x) : 0 < c ∧ 0 < x := by
  have hc' : 0 < c := by
    by_cases hpos : 0 < c
    · exact hpos
    · have hz : c = 0 := by omega
      rw [hz, Int.zero_mul] at h
      omega
  have hx : 0 < x := by
    by_cases hpos : 0 < x
    · exact hpos
    · have hn : x ≤ 0 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hn hc
      rw [Int.mul_zero] at hm
      omega
  exact ⟨hc', hx⟩

/-- Unlike rowHistory_pos_exists, this retains the positive branch weight at each recursive step. -/
theorem rowHistory_supported_exists : ∀ (ss : List Stage) (f : List Bool → Int),
    stagesOK ss → 0 < rowHistorySum ss f →
      ∃ xs, xs.length = ss.length ∧ 0 < rowAtomWeight ss xs ∧ 0 < f xs
  | [], f, _, h => ⟨[], rfl, by decide, h⟩
  | s :: ss, f, hok, h => by
    have hs := hok s (by simp)
    have ht : stagesOK ss := fun t ht => hok t (List.mem_cons_of_mem s ht)
    let z := rowHistorySum ss (fun xs => f (false :: xs))
    let o := rowHistorySum ss (fun xs => f (true :: xs))
    change 0 < s.drop*z + s.keep*o at h
    by_cases h0 : 0 < s.drop*z
    · obtain ⟨hd, hz⟩ := positive_contribution_factors s.drop z hs.2 h0
      obtain ⟨xs, hl, hw, hp⟩ := rowHistory_supported_exists ss
        (fun xs => f (false :: xs)) ht hz
      refine ⟨false :: xs, by simp [hl], ?_, hp⟩
      change 0 < s.drop * rowAtomWeight ss xs
      exact Int.mul_pos hd hw
    · have h1 : 0 < s.keep*o := by omega
      obtain ⟨hk, ho⟩ := positive_contribution_factors s.keep o hs.1 h1
      obtain ⟨xs, hl, hw, hp⟩ := rowHistory_supported_exists ss
        (fun xs => f (true :: xs)) ht ho
      refine ⟨true :: xs, by simp [hl], ?_, hp⟩
      change 0 < s.keep * rowAtomWeight ss xs
      exact Int.mul_pos hk hw

/-- Positive matrix mass supplies a valid matrix with a strictly positive product weight. -/
theorem matrix_supported_exists (ss : List Stage) (hok : stagesOK ss) :
    ∀ (n : Nat) (f : List (List Bool) → Int),
      0 < matrixSum ss n f →
        ∃ rows, validMatrix ss n rows ∧ 0 < matrixAtomWeight ss n rows ∧ 0 < f rows
  | 0, f, h => ⟨[], by simp [validMatrix], by simp [matrixAtomWeight], h⟩
  | n+1, f, h => by
    obtain ⟨row, hrow, hwrow, hp⟩ := rowHistory_supported_exists ss
      (fun row => matrixSum ss n (fun rows => f (row :: rows))) hok h
    obtain ⟨rows, hv, hwrows, hp'⟩ := matrix_supported_exists ss hok n
      (fun rows => f (row :: rows)) hp
    refine ⟨row :: rows, ⟨by simp [hv.1], ?_⟩, ?_, hp'⟩
    · intro r hr
      rcases List.mem_cons.mp hr with he | ht
      · rw [he]; exact hrow
      · exact hv.2 r ht
    · change 0 < rowAtomWeight ss row * matrixAtomWeight ss n rows
      exact Int.mul_pos hwrow hwrows

/-- Positive extra mass selects a member of positive occurrence weight, not merely positive payoff. -/
theorem extra_supported_exists {α : Type} (weight : α → Int)
    (hw : ∀ x, 0 ≤ weight x) (f : α → Int) : ∀ xs : List α,
      0 < extraSum weight xs f →
        ∃ x, x ∈ xs ∧ 0 < weight x ∧ 0 < f x
  | [], h => by simp [extraSum] at h
  | x :: xs, h => by
    change 0 < weight x * f x + extraSum weight xs f at h
    by_cases hx : 0 < weight x * f x
    · obtain ⟨hwx, hfx⟩ := positive_contribution_factors (weight x) (f x) (hw x) hx
      exact ⟨x, List.Mem.head xs, hwx, hfx⟩
    · have ht : 0 < extraSum weight xs f := by omega
      obtain ⟨y, hy, hwy, hfy⟩ := extra_supported_exists weight hw f xs ht
      exact ⟨y, List.mem_cons_of_mem x hy, hwy, hfy⟩

/-- Generic support-aware finite probabilistic method for arbitrary integer payoffs. -/
theorem joint_supported_exists {α : Type} (ss : List Stage) (n : Nat) (xs : List α)
    (weight : α → Int) (f : α → List (List Bool) → Int)
    (hok : stagesOK ss) (hw : ∀ x, 0 ≤ weight x)
    (h : 0 < jointSum ss n xs weight f) :
    ∃ x, x ∈ xs ∧ ∃ rows, validMatrix ss n rows ∧
      0 < jointAtomWeight ss n weight x rows ∧ 0 < f x rows := by
  obtain ⟨x, hx, hwx, hxp⟩ := extra_supported_exists weight hw
    (fun x => matrixSum ss n (f x)) xs h
  obtain ⟨rows, hv, hwr, hp⟩ := matrix_supported_exists ss hok n (f x) hxp
  refine ⟨x, hx, rows, hv, ?_, hp⟩
  change 0 < weight x * matrixAtomWeight ss n rows
  exact Int.mul_pos hwx hwr

/-- The two strict quarter budgets imply a strict majority of jointly good mass.
    No independence between the two bad events is assumed. -/
theorem joint_good_mass_gt_half {α : Type} (ss : List Stage) (n : Nat) (xs : List α)
    (weight : α → Int) (badSwitch : α → List (List Bool) → Bool)
    (hok : stagesOK ss) (hw : ∀ x, 0 ≤ weight x)
    (hq : 0 < stageTotal ss) (hz : 0 < extraTotal xs weight)
    (hmean : 16*stageTotal ss < (n : Int)*stageKeep ss)
    (hswitch : 4 * jointSum ss n xs weight (fun x rows => indicator (badSwitch x rows)) <
      extraTotal xs weight * stageTotal ss ^ n) :
    extraTotal xs weight * stageTotal ss ^ n <
      2 * jointSum ss n xs weight (fun x rows => indicator (!(badSwitch x rows || smallHistory ss n rows))) := by
  let good : α → List (List Bool) → Int :=
    fun x rows => indicator (!(badSwitch x rows || smallHistory ss n rows))
  let bad1 : α → List (List Bool) → Int := fun x rows => indicator (badSwitch x rows)
  let bad2 : α → List (List Bool) → Int := fun _ rows => indicator (smallHistory ss n rows)
  have hp : ∀ x rows, (1 : Int) ≤ good x rows + bad1 x rows + bad2 x rows := by
    intro x rows
    cases h1 : badSwitch x rows <;> cases h2 : smallHistory ss n rows <;>
      simp only [good, bad1, bad2, h1, h2, indicator] <;> decide
  have h := joint_mono ss n xs weight hok hw (fun _ _ => 1)
    (fun x rows => (good x rows + bad1 x rows) + bad2 x rows) hp
  rw [joint_total, joint_add ss n xs weight (fun x rows => good x rows + bad1 x rows) bad2,
    joint_add ss n xs weight good bad1] at h
  have hb2 : 4*jointSum ss n xs weight bad2 < extraTotal xs weight * stageTotal ss ^ n :=
    joint_small_lt_quarter ss n xs weight hok hq hmean hz
  have hb1 : 4*jointSum ss n xs weight bad1 < extraTotal xs weight * stageTotal ss ^ n := hswitch
  change extraTotal xs weight * stageTotal ss ^ n < 2 * jointSum ss n xs weight good
  omega

/-- The existing joint selection contract, strengthened by positive atom weight. -/
theorem joint_good_supported_exists {α : Type} (ss : List Stage) (n : Nat) (xs : List α)
    (weight : α → Int) (badSwitch : α → List (List Bool) → Bool)
    (hok : stagesOK ss) (hw : ∀ x, 0 ≤ weight x)
    (hq : 0 < stageTotal ss) (hz : 0 < extraTotal xs weight)
    (hmean : 16*stageTotal ss < (n : Int)*stageKeep ss)
    (hswitch : 4 * jointSum ss n xs weight (fun x rows => indicator (badSwitch x rows)) <
      extraTotal xs weight * stageTotal ss ^ n) :
    ∃ x, x ∈ xs ∧ ∃ rows, validMatrix ss n rows ∧
      0 < jointAtomWeight ss n weight x rows ∧
      badSwitch x rows = false ∧ smallHistory ss n rows = false := by
  let good : α → List (List Bool) → Int :=
    fun x rows => indicator (!(badSwitch x rows || smallHistory ss n rows))
  have hhalf : extraTotal xs weight * stageTotal ss ^ n <
      2 * jointSum ss n xs weight good :=
    joint_good_mass_gt_half ss n xs weight badSwitch hok hw hq hz hmean hswitch
  have ht : 0 < extraTotal xs weight * stageTotal ss ^ n :=
    Int.mul_pos hz (power_pos (stageTotal ss) hq n)
  have hg : 0 < jointSum ss n xs weight good := by omega
  obtain ⟨x, hx, rows, hv, hwp, hp⟩ := joint_supported_exists ss n xs weight good hok hw hg
  refine ⟨x, hx, rows, hv, hwp, ?_⟩
  cases h1 : badSwitch x rows <;> cases h2 : smallHistory ss n rows <;>
    simp [good, indicator, h1, h2] at hp ⊢

/-- G5.2 → G6: a successful full history of positive weight, with the derived degree gap. -/
theorem joint_good_with_gap_supported {α : Type} (ss : List Stage) (n : Nat) (xs : List α)
    (weight : α → Int) (badSwitch : α → List (List Bool) → Bool) (D : Int)
    (hok : stagesOK ss) (hw : ∀ x, 0 ≤ weight x)
    (hq : 0 < stageTotal ss) (hz : 0 < extraTotal xs weight)
    (hmean : 16*stageTotal ss < (n : Int)*stageKeep ss)
    (hgap : 2*(stageTotal ss*D) < (n : Int)*stageKeep ss)
    (hswitch : 4 * jointSum ss n xs weight (fun x rows => indicator (badSwitch x rows)) <
      extraTotal xs weight * stageTotal ss ^ n) :
    ∃ x, x ∈ xs ∧ ∃ rows, validMatrix ss n rows ∧
      0 < jointAtomWeight ss n weight x rows ∧
      badSwitch x rows = false ∧ smallHistory ss n rows = false ∧ D < retained (survivals rows) := by
  obtain ⟨x, hx, rows, hv, hwp, hs, hg⟩ :=
    joint_good_supported_exists ss n xs weight badSwitch hok hw hq hz hmean hswitch
  let a := stageKeep ss
  let b := stageTotal ss - stageKeep ss
  have he : a+b = stageTotal ss := by dsimp [a,b]; omega
  have hp : 0 < a+b := by rw [he]; exact hq
  have hm : 2*((a+b)*D) < (n : Int)*a := by rw [he]; exact hgap
  exact ⟨x, hx, rows, hv, hwp, hs, hg, degree_gap a b D n (survivals rows) hp hm hg⟩

#print axioms positive_contribution_factors
end FiniteIntegerChebyshev

#print axioms FiniteIntegerChebyshev.rowHistory_supported_exists
#print axioms FiniteIntegerChebyshev.matrix_supported_exists
#print axioms FiniteIntegerChebyshev.extra_supported_exists
#print axioms FiniteIntegerChebyshev.joint_supported_exists
#print axioms FiniteIntegerChebyshev.joint_good_mass_gt_half
#print axioms FiniteIntegerChebyshev.joint_good_supported_exists
#print axioms FiniteIntegerChebyshev.joint_good_with_gap_supported


/-! G4d/G5 bridge: survival marginal of the actual multiplicity law.
The old G4c2 and G5.2 sources are preserved. In the G4 tower the base
survival bit has integer weights L*fixedP and L*(a*L). Each new mask is
sampled on all original coordinates. The base address multiplicities
are included in these two weights, and marker worlds contribute only a
a fixed multiplicative factor. No conditioning on successful switching is performed.
-/
namespace GlobalSingletonEncoding

/-- Collapse the actual P alphabet to the two survival weights, including
all L choices of the marker address. This is a weighted identity for any
function of the entire mask, not just a first/second moment identity. -/
theorem g4e_base_word_mass (a q L : Nat) : ∀ n (V : List Bool → Nat),
    massSum (fun xs => wordWeight (rowP a q L) xs * V (xs.map g4cFreeRow))
      (finiteWords (pAlphabet L) n) =
    g4bMaskMass (L*fixedP a q L) (L*(a*L)) n V
  | 0,V => rfl
  | n+1,V => by
    let X := finiteWords (pAlphabet L) n
    let U := fun r : RowState => massSum (fun xs =>
      wordWeight (rowP a q L) (r::xs)*V ((r::xs).map g4cFreeRow)) X
    let W0 := fun xs : List RowState => wordWeight (rowP a q L) xs*V (false::xs.map g4cFreeRow)
    let W1 := fun xs : List RowState => wordWeight (rowP a q L) xs*V (true::xs.map g4cFreeRow)
    have hU : ∀ j, U (.U j) = fixedP a q L * massSum W0 X := by
      intro j
      change massSum (fun xs => fixedP a q L*wordWeight (rowP a q L) xs * V (false::xs.map g4cFreeRow)) X = _
      simp only [Nat.mul_assoc, W0, massSum_scale]
    have hS : ∀ j, U (.S j) = (a*L)*massSum W1 X := by
      intro j
      change massSum (fun xs => (a*L)*wordWeight (rowP a q L) xs * V (true::xs.map g4cFreeRow)) X = _
      simp only [Nat.mul_assoc, W1, massSum_scale]
    have e0 : massSum W0 X = g4bMaskMass (L*fixedP a q L) (L*(a*L)) n (fun bs => V (false::bs)) :=
      g4e_base_word_mass a q L n (fun bs => V (false::bs))
    have e1 : massSum W1 X = g4bMaskMass (L*fixedP a q L) (L*(a*L)) n (fun bs => V (true::bs)) :=
      g4e_base_word_mass a q L n (fun bs => V (true::bs))
    change massSum (fun xs => wordWeight (rowP a q L) xs * V (xs.map g4cFreeRow))
      (expandWords (pAlphabet L) X) = _
    rw [g4b_expand_mass]
    change massSum U (pAlphabet L) = _
    rw [pAlphabet_weight U _ _ hU hS L,e0,e1,g4b_mask_step,Nat.mul_add]
    ac_rfl

theorem g4e_base_marginal (a q L N : Nat) (decode : Nat → RCAddress) (V : List Bool → Nat) :
    massSum (fun l : G4BLower => V l.survivors) (g4cBaseLaw a q L N decode) =
      g4bMaskMass (L*fixedP a q L) (L*(a*L)) N V := by
  unfold g4cBaseLaw
  rw [g4c_push_mass]
  exact g4e_base_word_mass a q L N V

/-- Conjunction of two independent full masks. The first output coordinate
is false on three of the four input pairs and true only on (true,true).
The identity is also valid for zero weights and an empty cube. -/
theorem g4e_and_mass (z o x y : Nat) : ∀ n (V : List Bool → Nat),
    g4bMaskMass z o n (fun S => g4bMaskMass x y n (fun m => V (g4cSurvive S m))) =
      g4bMaskMass (z*(x+y)+o*x) (o*y) n V
  | 0,V => by simp [g4bMaskMass,finiteWords,massSum,wordWeight,g4cSurvive]
  | n+1,V => by
    let U := fun bs : List Bool => V (false::bs)
    let W := fun bs : List Bool => V (true::bs)
    let F := fun S => g4bMaskMass x y n (fun m => U (g4cSurvive S m))
    let G := fun S => g4bMaskMass x y n (fun m => W (g4cSurvive S m))
    have h0 : (fun S => g4bMaskMass x y (n+1) (fun m => V (g4cSurvive (false::S) m))) =
        (fun S => x*F S+y*F S) := by
      funext S
      rw [g4b_mask_step] <;> rfl
    have h1 : (fun S => g4bMaskMass x y (n+1) (fun m => V (g4cSurvive (true::S) m))) =
        (fun S => x*F S+y*G S) := by
      funext S
      rw [g4b_mask_step] <;> rfl
    have hf : g4bMaskMass z o n F = g4bMaskMass (z*(x+y)+o*x) (o*y) n U :=
      g4e_and_mass z o x y n U
    have hg : g4bMaskMass z o n G = g4bMaskMass (z*(x+y)+o*x) (o*y) n W :=
      g4e_and_mass z o x y n W
    rw [g4b_mask_step,h0,h1,g4b_mask_add,g4b_mask_add]
    simp only [g4b_mask_scale,hf,hg]
    rw [g4b_mask_step]
    change z*(x*g4bMaskMass (z*(x+y)+o*x) (o*y) n U+y*g4bMaskMass (z*(x+y)+o*x) (o*y) n U)+
      o*(x*g4bMaskMass (z*(x+y)+o*x) (o*y) n U+y*g4bMaskMass (z*(x+y)+o*x) (o*y) n W) = _
    simp only [Nat.mul_add,Nat.add_mul]
    ac_rfl

/-- The full law is still a list of concrete lower states. We push forward
only the observable `survivors`, without quotienting or choosing an
independent cube. -/
theorem g4e_extend_marginal (N Q : Nat) (ds : MarkerDomains) (addr : Nat → Option RCAddress)
    (K : Nat → G3BDNF) (law : List G4BLower) (V : List Bool → Nat) :
    massSum (fun l : G4BLower => V l.survivors) (g4cExtend N Q ds addr K law) =
      markerCount ds * massSum (fun l => g4bMaskMass (Q-1) 1 N (fun m => V (g4cSurvive l.survivors m))) law := by
  rw [g4c_extend_mass]
  unfold g4bLayerMass
  simp only [Nat.one_mul,g4cStep]
  calc
    _ = massSum (fun l : G4BLower => markerCount ds * g4bMaskMass (Q-1) 1 N
      (fun m => V (g4cSurvive l.survivors m))) law := by
      apply massSum_congr
      intro l _
      rw [massSum_const,markerWorlds_length,Nat.mul_comm]
    _ = _ := massSum_scale _ _ _

/-- (drop, keep) weights per original row. Q=0 is handled literally by
truncated subtraction in the original law; numerical admissibility of a
real stage ensures Q>0. Keeping a row still has weight one at each thinning.
-/
def g4eWeights (a q L : Nat) : G4CPlan → Nat × Nat
  | .base _ => (L*fixedP a q L,L*(a*L))
  | .push prior p =>
    let t := g4eWeights a q L prior
    (t.1*((g4cQ p-1)+1)+t.2*(g4cQ p-1),t.2)

def g4eExtras : G4CPlan → Nat
  | .base _ => 1
  | .push prior p => g4eExtras prior * markerCount p.ds

def g4eKeep (a q L : Nat) (p : G4CPlan) : Nat := (g4eWeights a q L p).2

def g4eDrop (a q L : Nat) (p : G4CPlan) : Nat := (g4eWeights a q L p).1

def g4eTotal (a q L : Nat) (p : G4CPlan) : Nat := g4eDrop a q L p + g4eKeep a q L p

/-- Exact pushforward from the *same* tower distribution as switching.
No lower-kernel conditions are needed for the marginal identity. -/
theorem g4e_tower_marginal (a q L N : Nat) (decode : Nat → RCAddress) : ∀ plan (V : List Bool → Nat),
    massSum (fun l : G4BLower => V l.survivors) (g4cTowerLaw a q L N decode plan) =
      g4eExtras plan * g4bMaskMass (g4eDrop a q L plan) (g4eKeep a q L plan) N V
  | .base p,V => by
    change _ = 1*g4bMaskMass (L*fixedP a q L) (L*(a*L)) N V
    rw [Nat.one_mul]
    exact g4e_base_marginal a q L N decode V
  | .push prior p,V => by
    let Q := g4cQ p
    let W := fun S => g4bMaskMass (Q-1) 1 N (fun m => V (g4cSurvive S m))
    change massSum (fun l : G4BLower => V l.survivors)
      (g4cExtend N Q p.ds p.addr p.K (g4cTowerLaw a q L N decode prior)) = _
    rw [g4e_extend_marginal]
    have ih := g4e_tower_marginal a q L N decode prior W
    change markerCount p.ds * massSum (fun l : G4BLower => W l.survivors)
      (g4cTowerLaw a q L N decode prior) = _
    rw [ih]
    have h := g4e_and_mass (g4eDrop a q L prior) (g4eKeep a q L prior) (Q-1) 1 N V
    change g4bMaskMass (g4eDrop a q L prior) (g4eKeep a q L prior) N W = _ at h
    rw [h,Nat.mul_one]
    change markerCount p.ds * (g4eExtras prior * _) = (g4eExtras prior * markerCount p.ds) * _
    rw [← Nat.mul_assoc, Nat.mul_comm (markerCount p.ds) (g4eExtras prior)] <;> rfl

theorem g4e_keep_exact (a q L : Nat) : ∀ plan, g4eKeep a q L plan = L*(a*L)
  | .base _ => rfl
  | .push prior _ => g4e_keep_exact a q L prior

theorem g4e_total_base (a q L : Nat) (p : G4CParams) (ha : a ≤ q) :
    g4eTotal a q L (.base p) = rowDenominator q L := by
  change L*fixedP a q L+L*(a*L) = rowDenominator q L
  rw [← Nat.mul_add,fixedP_add_free a q L ha]
  unfold rowDenominator
  ac_rfl

theorem g4e_total_step (a q L : Nat) (prior : G4CPlan) (p : G4CStage) (hQ : 1 ≤ g4cQ p) :
    g4eTotal a q L (.push prior p) = g4eTotal a q L prior * g4cQ p := by
  let z := g4eDrop a q L prior
  let o := g4eKeep a q L prior
  let Q := g4cQ p
  change z*((Q-1)+1)+o*(Q-1)+o = (z+o)*Q
  have he : Q-1+1=Q := Nat.sub_add_cancel hQ
  calc
    _ = z*((Q-1)+1)+o*((Q-1)+1) := by
      simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    _ = _ := by rw [he,Nat.add_mul]

theorem g4e_total_positive (a q L : Nat) (ha : a ≤ q) (hq : 0 < q) (hL : 0 < L) :
    ∀ plan, g4cPlanOK plan → 0 < g4eTotal a q L plan
  | .base p,_ => by
    rw [g4e_total_base a q L p ha]
    exact Nat.mul_pos (Nat.mul_pos hq hL) hL
  | .push prior p,h => by
    have hQ := g4b_Q_positive p.k p.lower.d p.upper.w h.2.2.depthPos
    rw [g4e_total_step a q L prior p hQ]
    exact Nat.mul_pos (g4e_total_positive a q L ha hq hL prior h.1) hQ

theorem g4e_extras_positive : ∀ plan, g4cPlanOK plan → 0 < g4eExtras plan
  | .base _,_ => Nat.zero_lt_succ 0
  | .push prior p,h => by
    have hh : 0 < markerCount p.ds := g4b_marker_positive p.ds (fun r hr =>
      Nat.lt_of_lt_of_le h.2.2.alphabetPos (h.2.2.markerSize r hr))
    exact Nat.mul_pos (g4e_extras_positive prior h.1) hh

theorem g4e_law_total (a q L N : Nat) (decode : Nat → RCAddress) (plan : G4CPlan) :
    (g4cTowerLaw a q L N decode plan).length = g4eExtras plan * (g4eTotal a q L plan)^N := by
  have h := g4e_tower_marginal a q L N decode plan (fun _ => 1)
  rw [massSum_const,Nat.one_mul,g4b_mask_total] at h
  exact h

/-- The following bridge uses the already audited Int Chebyshev module,
whose argument order is keep,drop (opposite to g4bMaskMass). -/
theorem g4e_cast_add (u v : Nat) : ((u+v : Nat) : Int) = (u : Int)+(v : Int) := rfl

theorem g4e_cast_mul (u v : Nat) : ((u*v : Nat) : Int) = (u : Int)*(v : Int) := rfl

theorem g4e_cast_pow (u : Nat) : ∀ n, ((u^n : Nat) : Int) = (u : Int)^n
  | 0 => rfl
  | n+1 => by rw [Nat.pow_succ,g4e_cast_mul,g4e_cast_pow u n,Int.pow_succ]

theorem g4e_wsum_bridge (z o : Nat) : ∀ n (V : List Bool → Nat),
    (g4bMaskMass z o n V : Int) = FiniteIntegerChebyshev.wsum (o : Int) (z : Int) n (fun bs => (V bs : Int))
  | 0,V => by simp [g4bMaskMass,finiteWords,massSum,wordWeight,FiniteIntegerChebyshev.wsum]
  | n+1,V => by
    simp only [g4b_mask_step,g4e_cast_add,g4e_cast_mul,
      g4e_wsum_bridge z o n (fun bs => V (false::bs)),g4e_wsum_bridge z o n (fun bs => V (true::bs)),FiniteIntegerChebyshev.wsum]

theorem g4e_retained_bridge : ∀ bs : List Bool,
    (g4FreeCount bs : Int) = FiniteIntegerChebyshev.retained bs
  | [] => rfl
  | false::bs => g4e_retained_bridge bs
  | true::bs => by
    change ((g4FreeCount bs+1 : Nat) : Int) = FiniteIntegerChebyshev.retained bs+1
    rw [g4e_cast_add,g4e_retained_bridge bs]
    rfl

def g4eSmall (z o N : Nat) (l : G4BLower) : Bool :=
  FiniteIntegerChebyshev.tooSmall (o : Int) (z : Int) N l.survivors

theorem g4e_mask_small_bound (z o N : Nat) (hq : 0 < z+o) (hm : 16*(z+o) < N*o) :
    4*g4bMaskMass z o N (fun bs => g4bIndicator
      (FiniteIntegerChebyshev.tooSmall (o : Int) (z : Int) N bs)) < (z+o)^N := by
  let P := FiniteIntegerChebyshev.tooSmall (o : Int) (z : Int) N
  let V := fun bs => g4bIndicator (P bs)
  have hpos : (0 : Int) < (o : Int)+(z : Int) := by omega
  have hmean : (16 : Int)*((o : Int)+(z : Int)) < (N : Int)*(o : Int) := by
    have hnat : 16*(o+z) < N*o := by rw [Nat.add_comm o z]; exact hm
    have hh : ((16*(o+z) : Nat) : Int) < ((N*o : Nat) : Int) := by omega
    rw [g4e_cast_mul,g4e_cast_add,g4e_cast_mul] at hh
    exact hh
  have h := FiniteIntegerChebyshev.bad_mass_lt_quarter (o : Int) (z : Int) N
    (by omega) (by omega) hpos hmean
  have he : (g4bMaskMass z o N V : Int) = FiniteIntegerChebyshev.badMass (o : Int) (z : Int) N := by
    rw [g4e_wsum_bridge]
    unfold FiniteIntegerChebyshev.badMass
    have eq : (fun bs => (V bs : Int)) = (fun bs => FiniteIntegerChebyshev.indicator (P bs)) := by
      funext bs
      cases hb : P bs <;> simp only [V,g4bIndicator,FiniteIntegerChebyshev.indicator,hb,Bool.false_eq_true,reduceIte] <;> rfl
    rw [eq] <;> rfl
  rw [← he] at h
  have hi : ((4*g4bMaskMass z o N V : Nat) : Int) < (((z+o)^N : Nat) : Int) := by
    rw [g4e_cast_mul,g4e_cast_pow,g4e_cast_add]
    rw [Int.add_comm (z : Int) (o : Int)]
    exact h
  change 4*g4bMaskMass z o N V < (z+o)^N
  omega

/-- G5's estimate now holds on the actual (unconditional) switching law. -/
theorem g4e_small_tower_bound (a q L N : Nat) (decode : Nat → RCAddress) (plan : G4CPlan)
    (hq : 0 < g4eTotal a q L plan) (hm : 16*g4eTotal a q L plan < N*g4eKeep a q L plan) :
    4*massSum (fun l => g4bIndicator (g4eSmall (g4eDrop a q L plan) (g4eKeep a q L plan) N l))
      (g4cTowerLaw a q L N decode plan) ≤ (g4cTowerLaw a q L N decode plan).length := by
  let z := g4eDrop a q L plan
  let o := g4eKeep a q L plan
  let V := fun bs => g4bIndicator (FiniteIntegerChebyshev.tooSmall (o : Int) (z : Int) N bs)
  change 4*massSum (fun l : G4BLower => V l.survivors) (g4cTowerLaw a q L N decode plan) ≤ _
  rw [g4e_tower_marginal a q L N decode plan V,g4e_law_total]
  have h := g4e_mask_small_bound z o N hq hm
  change 4*(g4eExtras plan * g4bMaskMass z o N V) ≤ g4eExtras plan*(z+o)^N
  rw [Nat.mul_left_comm 4]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt h)

/-- A finite support witness from the exact list law. The sum counts
multiplicities: even duplicated states represent actual positive atoms.
This does not assume independence of the two bad events. -/
theorem g4e_good_member {α : Type} (P Q : α → Bool) : ∀ xs : List α,
    0 < xs.length →
    4*massSum (fun x => g4bIndicator (!P x)) xs ≤ xs.length →
    4*massSum (fun x => g4bIndicator (!Q x)) xs ≤ xs.length →
    ∃ x, x ∈ xs ∧ P x = true ∧ Q x = true := by
  intro xs hn hp hq
  let F := fun x => g4bIndicator (!P x)+g4bIndicator (!Q x)
  have hfind : ∀ ys : List α, massSum F ys < ys.length → ∃ x, x ∈ ys ∧ P x = true ∧ Q x = true := by
    intro ys
    induction ys with
    | nil => intro h; exact False.elim (Nat.not_lt_zero _ h)
    | cons x ys ih =>
      intro h
      cases he : P x with
      | false =>
        have hf : 1 ≤ F x := by
          cases hf : Q x <;> simp [F,he,hf,g4bIndicator]
        have hh : massSum F ys < ys.length := by
          change F x+massSum F ys < ys.length+1 at h
          omega
        obtain ⟨y,hy,hp',hq'⟩ := ih hh
        exact ⟨y,List.mem_cons_of_mem x hy,hp',hq'⟩
      | true =>
        cases hf : Q x with
        | true => exact ⟨x,List.Mem.head ys,he,hf⟩
        | false =>
          have hh : 1 ≤ F x := by simp [F,he,hf,g4bIndicator]
          have ht : massSum F ys < ys.length := by
            change F x+massSum F ys < ys.length+1 at h
            omega
          obtain ⟨y,hy,hp',hq'⟩ := ih ht
          exact ⟨y,List.mem_cons_of_mem x hy,hp',hq'⟩
  apply hfind xs
  change massSum (fun x => g4bIndicator (!P x)+g4bIndicator (!Q x)) xs < xs.length
  rw [tcMass_add]
  omega

theorem g4e_degree_gap (z o N D : Nat) (l : G4BLower) (hq : 0 < z+o)
    (hg : 2*((z+o)*D) < N*o) (h : g4eSmall z o N l = false) : D < g4FreeCount l.survivors := by
  have hpos : (0 : Int) < (o : Int)+(z : Int) := by omega
  have hgap : (2 : Int)*(((o : Int)+(z : Int))*(D : Int)) < (N : Int)*(o : Int) := by
    have hnat : 2*((o+z)*D) < N*o := by rw [Nat.add_comm o z]; exact hg
    have hh : ((2*((o+z)*D) : Nat) : Int) < ((N*o : Nat) : Int) := by omega
    rw [g4e_cast_mul,g4e_cast_mul,g4e_cast_add,g4e_cast_mul] at hh
    exact hh
  have hi := FiniteIntegerChebyshev.degree_gap (o : Int) (z : Int) (D : Int) N l.survivors hpos hgap h
  rw [← g4e_retained_bridge] at hi
  omega

/-- Positive multiplicities allow extraction of actual histories, not a
spurious state assigned weight zero. -/
theorem g4e_repeat_positive {α : Type} (x y : α) : ∀ n,
    y ∈ g4cRepeat x n → 0 < n
  | 0,h => False.elim (List.not_mem_nil h)
  | n+1,_ => Nat.zero_lt_succ n

theorem g4e_push_supported {α β : Type} (W : α → Nat) (f : α → β) (xs : List α) (y : β)
    (h : y ∈ g4cPush W f xs) : ∃ x, x ∈ xs ∧ 0 < W x ∧ y = f x := by
  obtain ⟨x,hx,hy⟩ := (g4c_flat_mem (fun x => g4cRepeat (f x) (W x)) y xs).mp h
  exact ⟨x,hx,g4e_repeat_positive (f x) y (W x) hy,g4c_repeat_mem (f x) y (W x) hy⟩

def g4eSupported (a q L N : Nat) (decode : Nat → RCAddress) : G4CPlan → G4BLower → Prop
  | .base _,l => ∃ xs, xs ∈ finiteWords (pAlphabet L) N ∧ 0 < wordWeight (rowP a q L) xs ∧
      l = g4cBaseState decode xs
  | .push prior p,l => ∃ old, g4eSupported a q L N decode prior old ∧
      ∃ g, g ∈ markerWorlds p.ds ∧ ∃ m, m ∈ finiteWords [false,true] N ∧
        0 < wordWeight (tcWeight (g4cQ p-1) 1) m ∧ l = g4cStep p.addr p.K old g m

theorem g4e_tower_supported (a q L N : Nat) (decode : Nat → RCAddress) : ∀ plan l,
    l ∈ g4cTowerLaw a q L N decode plan → g4eSupported a q L N decode plan l
  | .base _,l,h => g4e_push_supported (wordWeight (rowP a q L)) (g4cBaseState decode) (finiteWords (pAlphabet L) N) l h
  | .push prior p,l,h => by
    change l ∈ g4cExtend N (g4cQ p) p.ds p.addr p.K (g4cTowerLaw a q L N decode prior) at h
    unfold g4cExtend at h
    obtain ⟨old,hold,hh⟩ := (g4c_flat_mem _ l _).mp h
    obtain ⟨g,hg,hp⟩ := (g4c_flat_mem _ l _).mp hh
    obtain ⟨m,hm,hpos,he⟩ := g4e_push_supported (wordWeight (tcWeight (g4cQ p-1) 1))
      (g4cStep p.addr p.K old g) (finiteWords [false,true] N) l hp
    exact ⟨old,g4e_tower_supported a q L N decode prior old hold,g,hg,m,hm,hpos,he⟩

/-- G4 + G5 on one finite law. The only probability premise here is the
already proved universal switching theorem; the small-cube estimate is
derived from G5 by the exact marginal identity above. -/
theorem g4e_joint_witness (a q L N D : Nat) (decode : Nat → RCAddress) (plan : G4CPlan)
    (hp : g4cPlanOK plan) (ha : a ≤ q) (hq : 0 < q) (hL : 0 < L)
    (hswitch : g4cAtParams (g4cTowerLaw a q L N decode plan) (g4cTop plan))
    (hden : 0 < (g4cTop plan).den) (hquarter : 4*(g4cTop plan).num ≤ (g4cTop plan).den)
    (hmean : 16*g4eTotal a q L plan < N*g4eKeep a q L plan)
    (hgap : 2*(g4eTotal a q L plan*D) < N*g4eKeep a q L plan)
    (Fs : List G3BDNF) (hF : Fs.length ≤ (g4cTop plan).H)
    (hw : ∀ F, F ∈ Fs → g3bWidth F (g4cTop plan).w) :
    ∃ l, l ∈ g4cTowerLaw a q L N decode plan ∧ g4eSupported a q L N decode plan l ∧
      D < g4FreeCount l.survivors ∧
      (∀ F, F ∈ Fs → ∃ T, g3TreeOK (g4FreeCount l.survivors) (g4cTop plan).d
        (fun b => g3bEval (l.val b) F) T) := by
  let law := g4cTowerLaw a q L N decode plan
  let t := g4cTop plan
  let z := g4eDrop a q L plan
  let o := g4eKeep a q L plan
  have ht := g4e_total_positive a q L ha hq hL plan hp
  have hpositive : 0 < law.length := by
    change 0 < (g4cTowerLaw a q L N decode plan).length
    rw [g4e_law_total]
    exact Nat.mul_pos (g4e_extras_positive plan hp) (positive_nat_power _ ht N)
  have hb := hswitch Fs hF hw
  have hS : 4*g4cBadMass law t.d Fs ≤ law.length := by
    apply cancel_positive_factor t.den _ _ hden
    calc
      _ = 4*(t.den*g4cBadMass law t.d Fs) := by ac_rfl
      _ ≤ 4*(t.num*law.length) := Nat.mul_le_mul_left _ hb
      _ = (4*t.num)*law.length := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hquarter
  have hG := g4e_small_tower_bound a q L N decode plan ht hmean
  let P := fun l : G4BLower => g4cGood l t.d Fs
  let Q := fun l : G4BLower => !(g4eSmall z o N l)
  have hQ : 4*massSum (fun l => g4bIndicator (!Q l)) law ≤ law.length := by
    simpa only [Q,Bool.not_not] using hG
  obtain ⟨l,hl,hp',hq'⟩ := g4e_good_member P Q law hpositive hS hQ
  have hs : g4eSmall z o N l = false := by
    cases he : g4eSmall z o N l with
    | false => rfl
    | true => simp only [Q,he,Bool.not_true] at hq'; cases hq'
  exact ⟨l,hl,g4e_tower_supported a q L N decode plan l hl,
    g4e_degree_gap z o N D l ht hgap hs,(g4c_good_iff l t.d Fs).mp hp'⟩

/-- All parameters use the exact dense plan of G4c2, with no new tower or
survivor law. This removes the switching-probability premise of the witness
result by invoking the previously certified finite dense induction. -/
def g4eDensePlan (N L : Nat) (tower : G4DDenseTower) : G4CPlan :=
  g4dPlan (g4dBuildTower (N*L) tower)

theorem g4e_dense_joint_witness (a q L N D : Nat) (tower : G4DDenseTower)
    (hp : g4dDenseOK (N*L) tower) (ha : a ≤ q) (hq : q ≤ fixedP a q L)
    (hmarg : q*L ≤ 2*fixedQ a q L) (hqpos : 0 < q) (hL : 0 < L) (hB : 0 < fixedQ a q L)
    (hc : 8*a*(g4cBottom (g4eDensePlan N L tower)).w < q)
    (hbudget : (g4cBottom (g4eDensePlan N L tower)).den*
      ((g4cBottom (g4eDensePlan N L tower)).H*((fixedP a q L)^N*
      (8*a*(g4cBottom (g4eDensePlan N L tower)).w)^((g4cBottom (g4eDensePlan N L tower)).d+1))) ≤
      (g4cBottom (g4eDensePlan N L tower)).num*
      (q^(g4cBottom (g4eDensePlan N L tower)).d*(fixedQ a q L)^N*
      (q-8*a*(g4cBottom (g4eDensePlan N L tower)).w)))
    (hden : 0 < (g4dTopParams tower).den) (hquarter : 4*(g4dTopParams tower).num ≤ (g4dTopParams tower).den)
    (hmean : 16*g4eTotal a q L (g4eDensePlan N L tower) < N*g4eKeep a q L (g4eDensePlan N L tower))
    (hgap : 2*(g4eTotal a q L (g4eDensePlan N L tower)*D) < N*g4eKeep a q L (g4eDensePlan N L tower))
    (Fs : List G3BDNF) (hF : Fs.length ≤ (g4dTopParams tower).H)
    (hw : ∀ F, F ∈ Fs → g3bWidth F (g4dTopParams tower).w) :
    ∃ l, l ∈ g4dDenseLaw a q L N tower ∧ g4eSupported a q L N (g4dBaseDecode N L) (g4eDensePlan N L tower) l ∧
      D < g4FreeCount l.survivors ∧
      (∀ F, F ∈ Fs → ∃ T, g3TreeOK (g4FreeCount l.survivors) (g4dTopParams tower).d
        (fun b => g3bEval (l.val b) F) T) := by
  let plan := g4eDensePlan N L tower
  have hplan : g4cPlanOK plan := g4d_plan_ok _ (g4d_build_ok (N*L) tower hp)
  have htop : g4cTop plan = g4dTopParams tower := g4d_build_top (N*L) tower
  have hsw := g4d_dense_tower_switching a q L N tower hp ha hq hmarg hqpos hB hc hbudget
  have hswitch : g4cAtParams (g4cTowerLaw a q L N (g4dBaseDecode N L) plan) (g4cTop plan) := by
    rw [htop]
    exact hsw
  have h := g4e_joint_witness a q L N D (g4dBaseDecode N L) plan hplan ha hqpos hL hswitch
    (by rw [htop]; exact hden) (by rw [htop]; exact hquarter) hmean hgap Fs
    (by rw [htop]; exact hF) (by rw [htop]; exact hw)
  rw [htop] at h
  exact h


#print axioms g4e_base_word_mass
#print axioms g4e_base_marginal
#print axioms g4e_and_mass
#print axioms g4e_extend_marginal
#print axioms g4e_tower_marginal
#print axioms g4e_keep_exact
#print axioms g4e_total_base
#print axioms g4e_total_step
#print axioms g4e_total_positive
#print axioms g4e_extras_positive
#print axioms g4e_law_total
#print axioms g4e_cast_add
#print axioms g4e_cast_mul
#print axioms g4e_cast_pow
#print axioms g4e_wsum_bridge
#print axioms g4e_retained_bridge
#print axioms g4e_mask_small_bound
#print axioms g4e_small_tower_bound
#print axioms g4e_good_member
#print axioms g4e_degree_gap
#print axioms g4e_repeat_positive
#print axioms g4e_push_supported
#print axioms g4e_tower_supported
#print axioms g4e_joint_witness
#print axioms g4e_dense_joint_witness

end GlobalSingletonEncoding


/-! G6a: actual base-slice semantics and finite query-machine separation.
No efficient enumeration claim. The finite machine is the unrolling of a
clocked computation, with nondeterministic multiplicity preserved. -/
namespace GlobalSingletonEncoding

-- The original row order is descending, exactly as in realizeRows.
def g6Or : List Bool → Bool
  | [] => false
  | b::bs => b || g6Or bs

theorem g6_embed_compose : ∀ S m b : List Bool, S.length = m.length →
    g4Embed S (g4Embed (g4bProject S m) b) = g4Embed (g4cSurvive S m) b
  | [], _, _, _ => rfl
  | _::_, [], _, h => by cases h
  | false::S, x::m, b, h => by
    have ht := g6_embed_compose S m b (Nat.succ.inj h)
    simpa only [g4Embed,g4bProject,g4cSurvive,Bool.false_and] using congrArg (List.cons false) ht
  | true::S, false::m, b, h => by
    have ht := g6_embed_compose S m b (Nat.succ.inj h)
    simpa only [g4Embed,g4bProject,g4cSurvive,Bool.true_and] using congrArg (List.cons false) ht
  | true::S, true::m, [], h => by
    have ht := g6_embed_compose S m [] (Nat.succ.inj h)
    simpa only [g4Embed,g4bProject,g4cSurvive,Bool.true_and] using congrArg (List.cons false) ht
  | true::S, true::m, v::b, h => by
    have ht := g6_embed_compose S m b (Nat.succ.inj h)
    simpa only [g4Embed,g4bProject,g4cSurvive,Bool.true_and] using congrArg (List.cons v) ht

theorem g6_embed_or : ∀ S b : List Bool, b.length = g4FreeCount S → g6Or (g4Embed S b) = g6Or b
  | [], [], _ => rfl
  | [], _::_, h => by cases h
  | false::S, b, h => g6_embed_or S b h
  | true::S, [], h => by
    simp only [g4FreeCount,List.length_nil] at h
    omega
  | true::S, v::b, h => by
    have ht : b.length = g4FreeCount S := by
      simp only [List.length_cons,g4FreeCount] at h
      omega
    change (v || g6Or (g4Embed S b)) = (v || g6Or b)
    rw [g6_embed_or S b ht]

theorem g6_or_read : ∀ bs : List Bool,
    g6Or bs = true ↔ ∃ i, i < bs.length ∧ btRead i bs = some true
  | [] => by
    constructor
    · intro h; cases h
    · rintro ⟨i,hi,_⟩; exact False.elim (Nat.not_lt_zero _ hi)
  | false::bs => by
    constructor
    · intro h
      obtain ⟨i,hi,hr⟩ := (g6_or_read bs).mp h
      exact ⟨i+1,by simp only [List.length_cons]; omega,hr⟩
    · rintro ⟨i,hi,hr⟩
      cases i with
      | zero => cases hr
      | succ i =>
        have ht : i < bs.length := by simp only [List.length_cons] at hi; omega
        exact (g6_or_read bs).mpr ⟨i,ht,hr⟩
  | true::bs => by
    constructor
    · intro _; exact ⟨0,by simp only [List.length_cons]; omega,rfl⟩
    · intro _; rfl

/-- A base row word and the *actual original-coordinate assignment* determine
base bit evaluation. This permits composition through the entire tower. -/
def g6RawBit (decode : Nat → RCAddress) (xs : List RowState) (original : List Bool) (i : Nat) : Bool :=
  match g4cResolve xs original (decode i).1 with
  | .U j => decide (j = (decode i).2)
  | _ => false

theorem g6_real_size_base_le (B : Nat) : ∀ tower, B ≤ g4dRealSize B tower
  | .base _ => Nat.le_refl _
  | .push prior p => by
    have h := g6_real_size_base_le B prior
    change B ≤ g4dRealSize B prior + (g4dRows 0 p.ds).length
    omega

/-- Physical emptiness: every actual base catalog bit in the given row is 0.
The address map comes from the dense catalog, not a separate target function. -/
def g6EmptyRow (N L : Nat) (l : G4BLower) (b : List Bool) (r : Nat) : Prop :=
  ∀ i, i < N*L → (g4dBaseDecode N L i).1 = r → l.val b i = false

def g6EmptyExists (N L : Nat) (l : G4BLower) (b : List Bool) : Prop :=
  ∃ r, r < N ∧ g6EmptyRow N L l b r

/-- A dropped or initially fixed row cannot be made empty by embedding.
The base word contains only U and S. Track the survivor mask as a submask. -/
theorem g6_survive_fits : ∀ S m, S.length = m.length → tcCubeFits S (g4cSurvive S m)
  | [], _, _ => True.intro
  | _::_, [], h => by cases h
  | x::xs,y::ys,h => by
    refine ⟨?_,g6_survive_fits xs ys (Nat.succ.inj h)⟩
    cases x <;> cases y <;> simp

theorem g6_fits_trans : ∀ S m b, tcCubeFits S m → tcCubeFits m b → tcCubeFits S b
  | [],[],[],_,_ => True.intro
  | [],[],_::_,_,h => False.elim h
  | [],_::_,_,h,_ => False.elim h
  | _::_,[],_,h,_ => False.elim h
  | _::_,_::_,[],_,h => False.elim h
  | _::xs,_::ys,_::bs,h1,h2 => ⟨fun hb => h1.1 (h2.1 hb),g6_fits_trans xs ys bs h1.2 h2.2⟩

theorem g6_fits_refl : ∀ bs, tcCubeFits bs bs
  | [] => True.intro
  | _::bs => ⟨fun h => h,g6_fits_refl bs⟩

/-- Strengthen the history witness with the fact that the final mask lies
inside the original mask of S rows. This is the actual base-row witness. -/
theorem g6_base_history_mask (a q L N : Nat) : ∀ tower l,
    l ∈ g4dDenseLaw a q L N tower →
    ∃ xs, xs ∈ finiteWords (pAlphabet L) N ∧ tcCubeFits (xs.map g4cFreeRow) l.survivors ∧
      (∀ b i, i < N*L → l.val b i = g6RawBit (g4dBaseDecode N L) xs (g4Embed l.survivors b) i) := by
  intro tower
  induction tower with
  | base p =>
    intro l hl
    change l ∈ g4cBaseLaw a q L N (g4dBaseDecode N L) at hl
    obtain ⟨xs,hxs,rfl⟩ := g4c_push_member _ _ _ l hl
    exact ⟨xs,hxs,g6_fits_refl _,fun _ _ _ => rfl⟩
  | push prior p ih =>
    intro l hl
    let st := g4dStage (g4dLayerInput (N*L) prior p)
    change l ∈ g4cExtend N (g4cQ st) st.ds st.addr st.K (g4dDenseLaw a q L N prior) at hl
    obtain ⟨old,hold,g,hg,m,hm,rfl⟩ := g4c_extend_member N (g4cQ st) st.ds st.addr st.K _ l hl
    obtain ⟨xs,hxs,hfit,hval⟩ := ih old hold
    have hslen : old.survivors.length = N := g4c_tower_original a q L N (g4dBaseDecode N L)
      (g4eDensePlan N L prior) old hold
    have hlen : old.survivors.length = m.length := hslen.trans ((finiteWords_mem [false,true] N m).mp hm).1.symm
    refine ⟨xs,hxs,g6_fits_trans _ _ _ hfit (g6_survive_fits old.survivors m hlen),?_⟩
    intro b i hi
    have hib : i < g4dRealSize (N*L) prior := Nat.lt_of_lt_of_le hi (g6_real_size_base_le _ prior)
    have hv := g4d_dense_lower_value (g4dTopParams prior) p.upper p.ds
      (g4dRealSize (N*L) prior) p.K p.k p.rounds p.L p.T old g m b i hib
    change (g4cStep st.addr st.K old g m).val b i = _
    change (g4cStep st.addr st.K old g m).val b i = _ at hv
    rw [hv,hval _ i hi,g6_embed_compose old.survivors m b hlen] <;> rfl

theorem g6_fits_read : ∀ S b i, tcCubeFits S b → btRead i b = some true → btRead i S = some true
  | [],[],i,_,h => by cases i <;> cases h
  | [],_::_,_,h,_ => False.elim h
  | _::_,[],_,h,_ => False.elim h
  | x::xs,y::ys,0,h,hr => by
    have hy : y = true := Option.some.inj hr
    have hx := h.1 hy
    change some x = some true
    rw [hx]
  | _::xs,_::ys,i+1,h,hr => g6_fits_read xs ys i h.2 hr

/-- The two indexing conventions agree: realizeRows addresses a row by
N-1-i, while btRead addresses the same list from its head. -/
theorem g6_free_read : ∀ xs r, r < xs.length →
    btRead (xs.length-1-r) (xs.map g4cFreeRow) = some (g4cFreeRow (realizeRows xs r))
  | [],r,h => by simp at h
  | x::xs,r,hr => by
    by_cases he : r = xs.length
    · subst r
      have hz : (x::xs).length-1-xs.length = 0 := by simp only [List.length_cons]; omega
      simp only [hz,List.map,btRead,realizeRows,ite_true]
    · have hlt : r < xs.length := by simp only [List.length_cons] at hr; omega
      have hi : (x::xs).length-1-r = (xs.length-1-r)+1 := by simp only [List.length_cons]; omega
      simpa only [hi,List.map,btRead,realizeRows,ite_eq_right he] using g6_free_read xs r hlt

/-- The row has a marker iff it has not been emptied. Every marker index
selected by P is in the actual address range, so the nonempty direction
uses a real catalog ID supplied by g4d_base_address. -/
theorem g6_row_empty_iff (N L : Nat) (xs : List RowState) (l : G4BLower) (b original : List Bool) (r : Nat)
    (hxs : xs ∈ finiteWords (pAlphabet L) N) (hr : r < N)
    (hfit : tcCubeFits (xs.map g4cFreeRow) original)
    (hval : ∀ i, i < N*L → l.val b i = g6RawBit (g4dBaseDecode N L) xs original i) :
    g6EmptyRow N L l b r ↔ btRead (N-1-r) original = some true := by
  obtain ⟨hl,ha⟩ := (finiteWords_mem (pAlphabet L) N xs).mp hxs
  have hp := (pAlphabet_mem L _).mp (ha _ (realizeRows_mem xs r (by rw [hl]; exact hr)))
  have hfree := g6_free_read xs r (by rw [hl]; exact hr)
  rw [hl] at hfree
  have hresolved : ∀ j, realizeRows xs r = .U j → g4cResolve xs original r = .U j := by
    intro j hj; simp only [g4cResolve,hj]
  have hnonempty : ∀ j, j < L → g4cResolve xs original r = .U j → ¬ g6EmptyRow N L l b r := by
    intro j hj hu hempty
    obtain ⟨i,hi,hd⟩ := g4d_base_address N L r j hr hj
    have hz := hval i hi
    have hf : l.val b i = true := by
      rw [hz]
      simp only [g6RawBit,hd,hu]
      exact decide_eq_true True.intro
    have he := hempty i hi (congrArg Prod.fst hd)
    rw [hf] at he
    cases he
  cases he : realizeRows xs r with
  | E => rw [he] at hp; cases hp
  | U j =>
    have hj : j < L := by rw [he] at hp; cases hp with | fixed _ hj => exact hj
    have hno := hnonempty j hj (hresolved j he)
    constructor
    · intro h; exact False.elim (hno h)
    · intro h
      have hh := g6_fits_read _ _ _ hfit h
      rw [he] at hfree
      change btRead (N-1-r) (xs.map g4cFreeRow) = some false at hfree
      rw [hfree] at hh; cases hh
  | S j =>
    have hj : j < L := by rw [he] at hp; cases hp with | free _ hj => exact hj
    by_cases hbit : btRead (N-1-r) original = some true
    · constructor
      · intro _; exact hbit
      · intro _ i hi hrow
        rw [hval i hi]
        unfold g6RawBit
        rw [hrow]
        simp only [g4cResolve,he,hl,ite_eq_left hbit]
    · have hu : g4cResolve xs original r = .U j := by
        simp only [g4cResolve,he,hl,ite_eq_right hbit]
      exact ⟨fun hh => False.elim (hnonempty j hj hu hh),fun hh => False.elim (hbit hh)⟩

/-- The target is OR on the chosen residual cube, not an independent OR
introduced after the switching theorem. -/
theorem g6_dense_empty_or (a q L N : Nat) (tower : G4DDenseTower) (l : G4BLower)
    (hl : l ∈ g4dDenseLaw a q L N tower) (b : List Bool) (hb : b.length = g4FreeCount l.survivors) :
    g6EmptyExists N L l b ↔ g6Or b = true := by
  obtain ⟨xs,hxs,hmask,hval⟩ := g6_base_history_mask a q L N tower l hl
  let v := g4Embed l.survivors b
  have hf : tcCubeFits (xs.map g4cFreeRow) v := g6_fits_trans _ _ _ hmask (g4_embed_fits _ _ hb)
  have hs : l.survivors.length = N := g4c_tower_original a q L N (g4dBaseDecode N L) (g4eDensePlan N L tower) l hl
  have hv : v.length = N := (g4_embed_length _ _).trans hs
  have hor : g6Or v = g6Or b := g6_embed_or _ _ hb
  rw [← hor,g6_or_read]
  constructor
  · rintro ⟨r,hr,he⟩
    exact ⟨N-1-r,by omega,(g6_row_empty_iff N L xs l b v r hxs hr hf (hval b)).mp he⟩
  · rintro ⟨i,hi,hr⟩
    have hrange : N-1-i < N := by omega
    have he : N-1-(N-1-i) = i := by omega
    refine ⟨N-1-i,hrange,(g6_row_empty_iff N L xs l b v (N-1-i) hxs hrange hf (hval b)).mpr ?_⟩
    rwa [he]

/-! The alternating dual functional, derived directly for shallow trees
from their accepting cylinders. All sums and counts are exact integers. -/
def g6I (b : Bool) : Int := if b then 1 else 0

def g6Sum {α : Type} (W : α → Int) : List α → Int
  | [] => 0
  | x::xs => W x + g6Sum W xs

def g6Lambda (n : Nat) (W : List Bool → Int) : Int := FiniteIntegerChebyshev.wsum (-1) 1 n W

theorem g6_sum_append {α : Type} (W : α → Int) : ∀ xs ys,
    g6Sum W (xs++ys) = g6Sum W xs + g6Sum W ys
  | [],ys => by simp only [List.nil_append,g6Sum,Int.zero_add]
  | x::xs,ys => by simp only [List.cons_append,g6Sum,g6_sum_append W xs ys,Int.add_assoc]

theorem g6_sum_map {α β : Type} (W : β → Int) (f : α → β) : ∀ xs,
    g6Sum W (xs.map f) = g6Sum (fun x => W (f x)) xs
  | [] => rfl
  | x::xs => by simp only [List.map,g6Sum,g6_sum_map W f xs]

theorem g6_sum_congr {α : Type} (W V : α → Int) : ∀ xs,
    (∀ x, x ∈ xs → W x = V x) → g6Sum W xs = g6Sum V xs
  | [],_ => rfl
  | x::xs,h => by
    simp only [g6Sum,h x (List.Mem.head xs),g6_sum_congr W V xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem g6_sum_scale {α : Type} (k : Int) (W : α → Int) : ∀ xs,
    g6Sum (fun x => k*W x) xs = k*g6Sum W xs
  | [] => by simp only [g6Sum,Int.mul_zero]
  | x::xs => by simp only [g6Sum,g6_sum_scale k W xs,Int.mul_add]

theorem g6_sum_zero {α : Type} : ∀ xs : List α, g6Sum (fun _ => (0 : Int)) xs = 0
  | [] => rfl
  | x::xs => by simp only [g6Sum,g6_sum_zero xs,Int.zero_add]

theorem g6_sum_lambda {α : Type} (n : Nat) (W : α → List Bool → Int) : ∀ xs,
    g6Lambda n (fun b => g6Sum (fun x => W x b) xs) = g6Sum (fun x => g6Lambda n (W x)) xs
  | [] => by
    change FiniteIntegerChebyshev.wsum (-1) 1 n (fun _ => 0) = 0
    rw [FiniteIntegerChebyshev.wsum_const,Int.zero_mul]
  | x::xs => by
    unfold g6Lambda
    change FiniteIntegerChebyshev.wsum (-1) 1 n (fun b => W x b + g6Sum (fun y => W y b) xs) = _
    rw [FiniteIntegerChebyshev.wsum_add]
    have h := g6_sum_lambda n W xs
    unfold g6Lambda at h
    rw [h] <;> rfl

theorem g6_lambda_congr (n : Nat) (W V : List Bool → Int)
    (h : ∀ b, b.length = n → W b = V b) : g6Lambda n W = g6Lambda n V :=
  FiniteIntegerChebyshev.wsum_congr (-1) 1 n W V h

theorem g6_lambda_zero (n : Nat) : g6Lambda n (fun _ => 0) = 0 := by
  unfold g6Lambda; rw [FiniteIntegerChebyshev.wsum_const,Int.zero_mul]

theorem g6_lambda_const (n : Nat) : g6Lambda (n+1) (fun _ => 1) = 0 := by
  unfold g6Lambda
  rw [FiniteIntegerChebyshev.wsum_const]
  change 1*((-1 : Int)+1)^(n+1) = 0
  rw [show (-1 : Int)+1 = 0 by decide,Int.pow_succ,Int.mul_zero,Int.mul_zero]

/-- Missing one coordinate annihilates the signed sum. The bound is on the
number of constrained coordinates, not the number of leaves. -/
theorem g6_cylinder_cancel : ∀ r : TCRequirements, tcQueries r < r.length →
    g6Lambda r.length (fun b => g6I (tcMatch r b)) = 0
  | [],h => False.elim (Nat.not_lt_zero _ h)
  | none::rs,h => by
    change (1 : Int)*g6Lambda rs.length (fun b => g6I (tcMatch rs b)) +
      (-1 : Int)*g6Lambda rs.length (fun b => g6I (tcMatch rs b)) = 0
    rw [← Int.add_mul,show (1 : Int)+(-1)=0 by decide,Int.zero_mul]
  | some false::rs,h => by
    have hq : tcQueries rs < rs.length := by
      rw [bt_queries_cons] at h
      simp only [btUsed,List.length_cons] at h
      omega
    change (1 : Int)*g6Lambda rs.length (fun b => g6I (tcMatch rs b)) +
      (-1 : Int)*g6Lambda rs.length (fun _ => 0) = 0
    rw [g6_cylinder_cancel rs hq,g6_lambda_zero,Int.mul_zero,Int.mul_zero,Int.add_zero]
  | some true::rs,h => by
    have hq : tcQueries rs < rs.length := by
      rw [bt_queries_cons] at h
      simp only [btUsed,List.length_cons] at h
      omega
    change (1 : Int)*g6Lambda rs.length (fun _ => 0) +
      (-1 : Int)*g6Lambda rs.length (fun b => g6I (tcMatch rs b)) = 0
    rw [g6_cylinder_cancel rs hq,g6_lambda_zero,Int.mul_zero,Int.mul_zero,Int.add_zero]

theorem g6_disjoint_count (n : Nat) (b : List Bool) (hb : b.length = n) : ∀ rs,
    tcDisjoint n rs → g6Sum (fun r => g6I (tcMatch r b)) rs = g6I (tcAny rs b)
  | [],_ => rfl
  | r::rs,h => by
    have hi := g6_disjoint_count n b hb rs h.2
    change g6I (tcMatch r b)+g6Sum (fun r => g6I (tcMatch r b)) rs = g6I (tcMatch r b || tcAny rs b)
    rw [hi]
    cases he : tcMatch r b with
    | false => cases hf : tcAny rs b <;> simp only [g6I,Bool.false_eq_true,reduceIte,Bool.false_or,Int.zero_add]
    | true =>
      have hmem := (finiteWords_mem [false,true] n b).mpr ⟨hb,fun v _ => by cases v <;> simp⟩
      have hz := h.1 b hmem he
      simp only [hz,g6I,reduceIte,Bool.false_eq_true,Bool.true_or,Int.add_zero]

theorem g6_tree_cancel (n : Nat) (T : BTTree) (hd : btDepth T < n) :
    g6Lambda n (fun b => g6I (btEval T b)) = 0 := by
  let rs := btAccepting n T
  have hsh : ∀ r, r ∈ rs → r.length = n ∧ tcQueries r < n := by
    intro r hr
    obtain ⟨hl,hq⟩ := bt_leaf_shape T (btBlank n) r hr
    obtain ⟨hbl,hbq⟩ := bt_blank_shape n
    rw [hbq,Nat.zero_add] at hq
    exact ⟨hl.trans hbl,Nat.lt_of_le_of_lt hq hd⟩
  have hpoint : ∀ b, b.length = n → g6I (btEval T b) = g6Sum (fun r => g6I (tcMatch r b)) rs := by
    intro b hb
    rw [g6_disjoint_count n b hb rs (bt_leaf_disjoint n T (btBlank n))]
    have he := bt_accepting_spec n T b hb
    cases h1 : btEval T b <;> cases h2 : tcAny rs b
    · rfl
    · have hx := he.mp h2; rw [h1] at hx; cases hx
    · have hx := he.mpr h1; rw [h2] at hx; cases hx
    · rfl
  rw [g6_lambda_congr n _ _ hpoint,g6_sum_lambda]
  calc
    _ = g6Sum (fun _ : TCRequirements => 0) rs := by
      apply g6_sum_congr
      intro r hr
      obtain ⟨hl,hq⟩ := hsh r hr
      have h := g6_cylinder_cancel r (by omega)
      rwa [hl] at h
    _ = 0 := g6_sum_zero rs

theorem g6_or_lambda : ∀ n, g6Lambda (n+1) (fun b => g6I (g6Or b)) = -1
  | 0 => rfl
  | n+1 => by
    change (1 : Int)*g6Lambda (n+1) (fun b => g6I (g6Or b)) +
      (-1 : Int)*g6Lambda (n+1) (fun _ => 1) = -1
    rw [g6_or_lambda n,g6_lambda_const,Int.mul_zero,Int.add_zero,Int.one_mul]

/-! Finite unrolled query machine. A choice node has two distinct
nondeterministic continuations even when their shapes are identical. -/
inductive G6Machine where
  | halt (ok : Bool)
  | choice (lo hi : G6Machine)
  | query (id : Nat) (lo hi : G6Machine)

def g6MachineCount (v : Nat → Bool) : G6Machine → Int
  | .halt b => g6I b
  | .choice l r => g6MachineCount v l + g6MachineCount v r
  | .query i l r => if v i then g6MachineCount v r else g6MachineCount v l

def g6MachineDepth : G6Machine → Nat
  | .halt _ => 0
  | .choice l r => max (g6MachineDepth l) (g6MachineDepth r)
  | .query _ l r => 1+max (g6MachineDepth l) (g6MachineDepth r)

def g6MachineScope (B : Nat) : G6Machine → Prop
  | .halt _ => True
  | .choice l r => g6MachineScope B l ∧ g6MachineScope B r
  | .query i l r => i < B ∧ g6MachineScope B l ∧ g6MachineScope B r

def g6Traces : G6Machine → List G3BConj
  | .halt false => []
  | .halt true => [[]]
  | .choice l r => g6Traces l ++ g6Traces r
  | .query i l r => (g6Traces l).map (fun t => (i,false)::t) ++
      (g6Traces r).map (fun t => (i,true)::t)

theorem g6_trace_shape (B : Nat) : ∀ M t, g6MachineScope B M → t ∈ g6Traces M →
    t.length ≤ g6MachineDepth M ∧ ∀ p, p ∈ t → p.1 < B
  | .halt false,_,_,h => by cases h
  | .halt true,t,_,h => by
    rcases List.mem_cons.mp h with he | ht
    · subst t; exact ⟨Nat.le_refl 0,fun _ h => False.elim (List.not_mem_nil h)⟩
    · exact False.elim (List.not_mem_nil ht)
  | .choice l r,t,hscope,h => by
    rcases List.mem_append.mp h with hm | hm
    · obtain ⟨hd,hs⟩ := g6_trace_shape B l t hscope.1 hm
      exact ⟨Nat.le_trans hd (Nat.le_max_left _ _),hs⟩
    · obtain ⟨hd,hs⟩ := g6_trace_shape B r t hscope.2 hm
      exact ⟨Nat.le_trans hd (Nat.le_max_right _ _),hs⟩
  | .query i l r,t,hscope,h => by
    rcases List.mem_append.mp h with hm | hm
    · obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
      subst t
      obtain ⟨hd,hs⟩ := g6_trace_shape B l u hscope.2.1 hu
      refine ⟨?_,?_⟩
      · have hh : g6MachineDepth l ≤ max (g6MachineDepth l) (g6MachineDepth r) := Nat.le_max_left _ _
        simp only [List.length_cons,g6MachineDepth]; omega
      · intro p hp
        rcases List.mem_cons.mp hp with he | ht
        · subst p; exact hscope.1
        · exact hs p ht
    · obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
      subst t
      obtain ⟨hd,hs⟩ := g6_trace_shape B r u hscope.2.2 hu
      refine ⟨?_,?_⟩
      · have hh : g6MachineDepth r ≤ max (g6MachineDepth l) (g6MachineDepth r) := Nat.le_max_right _ _
        simp only [List.length_cons,g6MachineDepth]; omega
      · intro p hp
        rcases List.mem_cons.mp hp with he | ht
        · subst p; exact hscope.1
        · exact hs p ht

theorem g6_conj_cons (v : Nat → Bool) (i : Nat) (b : Bool) (t : G3BConj) :
    g6I (g3bConj v ((i,b)::t)) = if v i = b then g6I (g3bConj v t) else 0 := by
  change g6I (decide (v i = b) && g3bConj v t) = _
  by_cases h : v i = b <;> simp [h,g6I]

theorem g6_trace_cons_count (v : Nat → Bool) (i : Nat) (b : Bool) (ts : List G3BConj) :
    g6Sum (fun t => g6I (g3bConj v t)) (ts.map (fun t => (i,b)::t)) =
      if v i = b then g6Sum (fun t => g6I (g3bConj v t)) ts else 0 := by
  rw [g6_sum_map]
  by_cases h : v i = b
  · simp only [ite_eq_left h]
    apply g6_sum_congr
    intro t _; rw [g6_conj_cons,ite_eq_left h]
  · simp only [ite_eq_right h]
    calc
      _ = g6Sum (fun _ : G3BConj => 0) ts := by
        apply g6_sum_congr
        intro t _; rw [g6_conj_cons,ite_eq_right h]
      _ = 0 := g6_sum_zero ts

/-- Exact counting, including inconsistent and repeated query transcripts.
No deduplication of nondeterministic paths is permitted. -/
theorem g6_trace_count (v : Nat → Bool) : ∀ M,
    g6MachineCount v M = g6Sum (fun t => g6I (g3bConj v t)) (g6Traces M)
  | .halt false => rfl
  | .halt true => rfl
  | .choice l r => by
    simp only [g6MachineCount,g6Traces,g6_sum_append,g6_trace_count v l,g6_trace_count v r]
  | .query i l r => by
    simp only [g6MachineCount,g6Traces,g6_sum_append,g6_trace_cons_count,← g6_trace_count v l,← g6_trace_count v r]
    cases v i <;> simp

/-! Compile accepting transcripts using the single jointly certified family
of oracle-bit trees. Signed literals and repeated reads are preserved. -/
def g6BitFormula (i : Nat) : G3BDNF := [[(i,true)]]
def g6BitFamily (B : Nat) : List G3BDNF := (digitAlphabet B).map g6BitFormula

theorem g6_bit_family_length (B : Nat) : (g6BitFamily B).length = B := by
  simp only [g6BitFamily,List.length_map,digitAlphabet_length]

theorem g6_bit_family_width (B w : Nat) (hw : 1 ≤ w) : ∀ F, F ∈ g6BitFamily B → g3bWidth F w := by
  intro F h
  obtain ⟨i,_,he⟩ := List.mem_map.mp h
  subst F
  intro t ht
  rcases List.mem_cons.mp ht with he | he
  · subst t; exact hw
  · exact False.elim (List.not_mem_nil he)

theorem g6_bit_eval (v : Nat → Bool) (i : Nat) : g3bEval v (g6BitFormula i) = v i := by
  cases h : v i <;> simp [g6BitFormula,g3bEval,g3bConj,g3bLit,h]

theorem g6_bit_certificates (B n d : Nat) (v : List Bool → Nat → Bool)
    (h : ∀ F, F ∈ g6BitFamily B → ∃ T, g3TreeOK n d (fun b => g3bEval (v b) F) T) :
    ∀ i, i < B → ∃ T, g3TreeOK n d (fun b => v b i) T := by
  intro i hi
  obtain ⟨T,ht⟩ := h (g6BitFormula i) (List.mem_map.mpr ⟨i,(digitAlphabet_mem B i).mpr hi,rfl⟩)
  exact ⟨T,ht.1,fun b hb => (ht.2 b hb).trans (g6_bit_eval (v b) i)⟩

theorem g6_conj_tree (B n d : Nat) (v : List Bool → Nat → Bool)
    (hbits : ∀ i, i < B → ∃ T, g3TreeOK n d (fun b => v b i) T) : ∀ t : G3BConj,
    (∀ p, p ∈ t → p.1 < B) → ∃ T, g3TreeOK n (t.length*d) (fun b => g3bConj (v b) t) T
  | [],_ => ⟨.leaf true,by simp [btDepth],fun _ _ => rfl⟩
  | (i,sign)::ts,hs => by
    obtain ⟨A,hA⟩ := hbits i (hs (i,sign) (List.Mem.head _))
    obtain ⟨C,hC⟩ := g6_conj_tree B n d v hbits ts (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    have hzero : btDepth (.leaf false) ≤ ts.length*d := Nat.zero_le _
    cases sign with
    | false =>
      refine ⟨g3Bind n A C (.leaf false),?_,?_⟩
      · have h := g3_bind_depth n (ts.length*d) C (.leaf false) hC.1 hzero A
        have h' := Nat.le_trans h (Nat.add_le_add_right hA.1 _)
        simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm] using h'
      · intro b hb
        rw [g3_bind_eval n b hb,hA.2 b hb]
        rw [hC.2 b hb]
        cases h : v b i <;> simp [h,btEval,g3bConj,g3bLit]
    | true =>
      refine ⟨g3Bind n A (.leaf false) C,?_,?_⟩
      · have h := g3_bind_depth n (ts.length*d) (.leaf false) C hzero hC.1 A
        have h' := Nat.le_trans h (Nat.add_le_add_right hA.1 _)
        simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm] using h'
      · intro b hb
        rw [g3_bind_eval n b hb,hA.2 b hb,hC.2 b hb]
        cases h : v b i <;> simp [h,btEval,g3bConj,g3bLit]

def g6TreeCount (ts : List BTTree) (b : List Bool) : Int := g6Sum (fun T => g6I (btEval T b)) ts

theorem g6_trace_trees (B n d time : Nat) (v : List Bool → Nat → Bool)
    (hbits : ∀ i, i < B → ∃ T, g3TreeOK n d (fun b => v b i) T) : ∀ ts : List G3BConj,
    (∀ t, t ∈ ts → t.length ≤ time ∧ ∀ p, p ∈ t → p.1 < B) →
    ∃ trees : List BTTree, (∀ T, T ∈ trees → btDepth T ≤ time*d) ∧
      ∀ b, b.length = n → g6TreeCount trees b = g6Sum (fun t => g6I (g3bConj (v b) t)) ts
  | [],_ => ⟨[],fun _ h => False.elim (List.not_mem_nil h),fun _ _ => rfl⟩
  | t::ts,ht => by
    obtain ⟨hlen,hscope⟩ := ht t (List.Mem.head _)
    obtain ⟨T,hT⟩ := g6_conj_tree B n d v hbits t hscope
    obtain ⟨trees,hd,he⟩ := g6_trace_trees B n d time v hbits ts (fun u hu => ht u (List.mem_cons_of_mem _ hu))
    refine ⟨T::trees,?_,?_⟩
    · intro U hu
      rcases List.mem_cons.mp hu with he | hm
      · subst U; exact Nat.le_trans hT.1 (Nat.mul_le_mul_right d hlen)
      · exact hd U hm
    · intro b hb
      change g6I (btEval T b)+g6TreeCount trees b = g6I (g3bConj (v b) t)+_
      rw [hT.2 b hb,he b hb]

theorem g6_machine_trees (B n d time : Nat) (v : List Bool → Nat → Bool) (M : G6Machine)
    (hbits : ∀ i, i < B → ∃ T, g3TreeOK n d (fun b => v b i) T)
    (hs : g6MachineScope B M) (hd : g6MachineDepth M ≤ time) :
    ∃ trees : List BTTree, (∀ T, T ∈ trees → btDepth T ≤ time*d) ∧
      ∀ b, b.length = n → g6TreeCount trees b = g6MachineCount (v b) M := by
  obtain ⟨trees,ht,he⟩ := g6_trace_trees B n d time v hbits (g6Traces M) (fun t hm => by
    obtain ⟨hw,hsc⟩ := g6_trace_shape B M t hs hm
    exact ⟨Nat.le_trans hw hd,hsc⟩)
  exact ⟨trees,ht,fun b hb => (he b hb).trans (g6_trace_count (v b) M).symm⟩

/-! Multiplication of counting functions is implemented by Cartesian
products of trees. No monomial enumeration or cancellation assumption. -/
def g6AndTree (n : Nat) (A C : BTTree) : BTTree := g3Bind n A (.leaf false) C

theorem g6_and_depth (n : Nat) (A C : BTTree) : btDepth (g6AndTree n A C) ≤ btDepth A + btDepth C :=
  g3_bind_depth n (btDepth C) (.leaf false) C (Nat.zero_le _) (Nat.le_refl _) A

theorem g6_and_count (n : Nat) (A C : BTTree) (b : List Bool) (hb : b.length = n) :
    g6I (btEval (g6AndTree n A C) b) = g6I (btEval A b)*g6I (btEval C b) := by
  unfold g6AndTree
  rw [g3_bind_eval n b hb]
  cases btEval A b <;> cases btEval C b <;> simp [g6I,btEval]

def g6Products (n : Nat) : List BTTree → List BTTree → List BTTree
  | [],_ => []
  | x::xs,ys => ys.map (g6AndTree n x) ++ g6Products n xs ys

theorem g6_product_depth (n D E : Nat) : ∀ xs ys,
    (∀ T, T ∈ xs → btDepth T ≤ D) → (∀ T, T ∈ ys → btDepth T ≤ E) →
    ∀ T, T ∈ g6Products n xs ys → btDepth T ≤ D+E
  | [],_,_,_,_,h => False.elim (List.not_mem_nil h)
  | x::xs,ys,hx,hy,T,h => by
    rcases List.mem_append.mp h with hm | hm
    · obtain ⟨y,hy',he⟩ := List.mem_map.mp hm
      subst T
      exact Nat.le_trans (g6_and_depth n x y) (Nat.add_le_add (hx x (List.Mem.head _)) (hy y hy'))
    · exact g6_product_depth n D E xs ys (fun u hu => hx u (List.mem_cons_of_mem _ hu)) hy T hm

theorem g6_product_count (n : Nat) (b : List Bool) (hb : b.length = n) : ∀ xs ys,
    g6TreeCount (g6Products n xs ys) b = g6TreeCount xs b * g6TreeCount ys b
  | [],ys => by simp only [g6TreeCount,g6Products,g6Sum,Int.zero_mul]
  | x::xs,ys => by
    have h : g6Sum (fun T => g6I (btEval T b)) (ys.map (g6AndTree n x)) =
        g6I (btEval x b)*g6TreeCount ys b := by
      rw [g6_sum_map]
      calc
        _ = g6Sum (fun y => g6I (btEval x b)*g6I (btEval y b)) ys :=
          g6_sum_congr _ _ _ (fun y _ => g6_and_count n x y b hb)
        _ = _ := g6_sum_scale _ _ _
    unfold g6TreeCount
    rw [g6Products,g6_sum_append,h]
    have ht := g6_product_count n b hb xs ys
    unfold g6TreeCount at ht
    rw [ht]
    change g6I (btEval x b)*g6TreeCount ys b+g6TreeCount xs b*g6TreeCount ys b =
      (g6I (btEval x b)+g6TreeCount xs b)*g6TreeCount ys b
    rw [Int.add_mul]

def g6PowerTrees (n : Nat) (ts : List BTTree) : Nat → List BTTree
  | 0 => [.leaf true]
  | k+1 => g6Products n (g6PowerTrees n ts k) ts

theorem g6_power_depth (n D : Nat) (ts : List BTTree) (hd : ∀ T, T ∈ ts → btDepth T ≤ D) : ∀ k T,
    T ∈ g6PowerTrees n ts k → btDepth T ≤ k*D
  | 0,T,h => by
    rcases List.mem_cons.mp h with he | he
    · subst T; exact Nat.zero_le _
    · exact False.elim (List.not_mem_nil he)
  | k+1,T,h => by
    have he := g6_product_depth n (k*D) D (g6PowerTrees n ts k) ts (g6_power_depth n D ts hd k) hd T h
    simpa only [Nat.succ_mul] using he

theorem g6_power_count (n : Nat) (ts : List BTTree) (b : List Bool) (hb : b.length = n) : ∀ k,
    g6TreeCount (g6PowerTrees n ts k) b = (g6TreeCount ts b)^k
  | 0 => by simp [g6PowerTrees,g6TreeCount,g6Sum,g6I,btEval]
  | k+1 => by
    rw [g6PowerTrees,g6_product_count n b hb,g6_power_count n ts b hb k,Int.pow_succ]

theorem g6_tree_sum_cancel (n : Nat) (ts : List BTTree) (hd : ∀ T, T ∈ ts → btDepth T < n) :
    g6Lambda n (g6TreeCount ts) = 0 := by
  unfold g6TreeCount
  rw [g6_sum_lambda]
  calc
    _ = g6Sum (fun _ : BTTree => 0) ts := g6_sum_congr _ _ _ (fun T h => g6_tree_cancel n T (hd T h))
    _ = 0 := g6_sum_zero ts

/-! A constructive modular mismatch: no global choice of witnesses is
required. The alternating functional respects congruence over Z. -/
theorem g6_mod_multiple (p x y : Int) (h : x % p = y % p) : ∃ k : Int, x = y+p*k := by
  have hx := Int.emod_add_mul_ediv x p
  have hy := Int.emod_add_mul_ediv y p
  refine ⟨x/p-y/p,?_⟩
  rw [Int.mul_sub]
  omega

theorem g6_lambda_congr_mod (p : Int) : ∀ n (W V : List Bool → Int),
    (∀ b, b.length = n → ∃ k : Int, W b = V b+p*k) →
    ∃ k : Int, g6Lambda n W = g6Lambda n V+p*k
  | 0,W,V,h => h [] rfl
  | n+1,W,V,h => by
    obtain ⟨k0,h0⟩ := g6_lambda_congr_mod p n (fun b => W (false::b)) (fun b => V (false::b))
      (fun b hb => h _ (by simp only [List.length_cons,hb]))
    obtain ⟨k1,h1⟩ := g6_lambda_congr_mod p n (fun b => W (true::b)) (fun b => V (true::b))
      (fun b hb => h _ (by simp only [List.length_cons,hb]))
    refine ⟨k0-k1,?_⟩
    change (1 : Int)*g6Lambda n (fun b => W (false::b)) + (-1 : Int)*g6Lambda n (fun b => W (true::b)) =
      (1 : Int)*g6Lambda n (fun b => V (false::b)) + (-1 : Int)*g6Lambda n (fun b => V (true::b)) + p*(k0-k1)
    rw [h0,h1,Int.mul_sub]
    simp only [Int.neg_mul,Int.one_mul,Int.mul_add] <;> omega

theorem g6_no_unit_multiple (p k : Int) (hp : 2 ≤ p) : p*k ≠ 1 := by
  intro he
  by_cases hk : k ≤ 0
  · have hh := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ p by omega)
    rw [Int.mul_zero,he] at hh
    omega
  · have hh := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ p by omega)
    rw [Int.mul_one,he] at hh
    omega

theorem g6_scan_mod {α : Type} (p : Int) (W V : α → Int) : ∀ xs : List α,
    (∀ b, b ∈ xs → W b % p = V b % p) ∨ ∃ b, b ∈ xs ∧ W b % p ≠ V b % p
  | [] => Or.inl (fun _ h => False.elim (List.not_mem_nil h))
  | x::xs => by
    by_cases he : W x % p = V x % p
    · rcases g6_scan_mod p W V xs with ha | ⟨b,hb,hm⟩
      · apply Or.inl
        intro b hb
        rcases List.mem_cons.mp hb with he' | ht
        · subst b; exact he
        · exact ha b ht
      · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,hm⟩
    · exact Or.inr ⟨x,List.Mem.head _,he⟩

theorem g6_mod_witness (p : Int) (hp : 2 ≤ p) (n : Nat) (hn : 0 < n) (W : List Bool → Int)
    (hz : g6Lambda n W = 0) : ∃ b, b.length = n ∧ W b % p ≠ g6I (g6Or b) % p := by
  let V := fun b => g6I (g6Or b)
  rcases g6_scan_mod p W V (finiteWords [false,true] n) with ha | ⟨b,hb,hm⟩
  · have h : ∀ b, b.length = n → ∃ k : Int, W b = V b+p*k := by
      intro b hb
      apply g6_mod_multiple p
      exact ha b ((finiteWords_mem [false,true] n b).mpr ⟨hb,fun x _ => by cases x <;> simp⟩)
    obtain ⟨k,hk⟩ := g6_lambda_congr_mod p n W V h
    have hor : g6Lambda n V = -1 := by
      cases n with
      | zero => omega
      | succ n => exact g6_or_lambda n
    rw [hz,hor] at hk
    exact False.elim (g6_no_unit_multiple p k hp (by omega))
  · exact ⟨b,((finiteWords_mem [false,true] n b).mp hb).1,hm⟩

/-- Finite algebraic separation for the actual accepting-path count. The
only tree premise is the jointly obtained bit family; no degree premise. -/
theorem g6_machine_power_witness (B n d time p : Nat) (hp : 2 ≤ p) (v : List Bool → Nat → Bool) (M : G6Machine)
    (hs : g6MachineScope B M) (hd : g6MachineDepth M ≤ time)
    (hgap : (p-1)*(time*d) < n)
    (hbits : ∀ i, i < B → ∃ T, g3TreeOK n d (fun b => v b i) T) :
    ∃ b, b.length = n ∧ (g6MachineCount (v b) M)^(p-1) % (p : Int) ≠ g6I (g6Or b) % (p : Int) := by
  obtain ⟨ts,ht,he⟩ := g6_machine_trees B n d time v M hbits hs hd
  let powers := g6PowerTrees n ts (p-1)
  have hcancel : g6Lambda n (g6TreeCount powers) = 0 := g6_tree_sum_cancel n powers
    (fun T h => Nat.lt_of_le_of_lt (g6_power_depth n (time*d) ts ht (p-1) T h) hgap)
  obtain ⟨b,hb,hm⟩ := g6_mod_witness (p : Int) (by omega) n (by omega) _ hcancel
  have hh := g6_power_count n ts b hb (p-1)
  change g6TreeCount powers b = _ at hh
  rw [he b hb] at hh
  exact ⟨b,hb,by simpa only [hh] using hm⟩

/-- The elementary Fermat interface is stated explicitly. For prime p the
usual integer Fermat theorem discharges it analytically. No primality or
number-theoretic library is silently assumed by the finite kernel. -/
def g6FermatIndicator (p : Nat) : Prop := ∀ c : Int,
    c^(p-1) % (p : Int) = g6I (decide (c % (p : Int) ≠ 0))

theorem g6_machine_mod_witness (B n d time p : Nat) (hp : 2 ≤ p) (hfermat : g6FermatIndicator p)
    (v : List Bool → Nat → Bool) (M : G6Machine)
    (hs : g6MachineScope B M) (hd : g6MachineDepth M ≤ time)
    (hgap : (p-1)*(time*d) < n)
    (hbits : ∀ i, i < B → ∃ T, g3TreeOK n d (fun b => v b i) T) :
    ∃ b, b.length = n ∧ decide (g6MachineCount (v b) M % (p : Int) ≠ 0) ≠ g6Or b := by
  obtain ⟨b,hb,hm⟩ := g6_machine_power_witness B n d time p hp v M hs hd hgap hbits
  refine ⟨b,hb,?_⟩
  intro he
  rw [hfermat (g6MachineCount (v b) M),he] at hm
  have hsmall : g6I (g6Or b) % (p : Int) = g6I (g6Or b) := by
    cases h : g6Or b with
    | false => simp [g6I]
    | true =>
      change (1 : Int) % (p : Int) = 1
      exact Int.emod_eq_of_lt (by omega) (by omega)
  exact hm hsmall.symm

/-- This is the finite separation stage on the actual dense tower law.
The query bound and scope belong to the finite unrolled machine, and the
Fermat interface is explicit. There is no assumed polynomial-degree bound,
no assumed target-OR identity, and no independent good-cube premise. -/
theorem g6_dense_finite_mod_error (a q L N time p : Nat) (tower : G4DDenseTower) (M : G6Machine)
    (hp : g4dDenseOK (N*L) tower) (ha : a ≤ q) (hq : q ≤ fixedP a q L)
    (hmarg : q*L ≤ 2*fixedQ a q L) (hqpos : 0 < q) (hL : 0 < L) (hB : 0 < fixedQ a q L)
    (hc : 8*a*(g4cBottom (g4eDensePlan N L tower)).w < q)
    (hbudget : (g4cBottom (g4eDensePlan N L tower)).den*
      ((g4cBottom (g4eDensePlan N L tower)).H*((fixedP a q L)^N*
      (8*a*(g4cBottom (g4eDensePlan N L tower)).w)^((g4cBottom (g4eDensePlan N L tower)).d+1))) ≤
      (g4cBottom (g4eDensePlan N L tower)).num*
      (q^(g4cBottom (g4eDensePlan N L tower)).d*(fixedQ a q L)^N*
      (q-8*a*(g4cBottom (g4eDensePlan N L tower)).w)))
    (hden : 0 < (g4dTopParams tower).den) (hquarter : 4*(g4dTopParams tower).num ≤ (g4dTopParams tower).den)
    (hmean : 16*g4eTotal a q L (g4eDensePlan N L tower) < N*g4eKeep a q L (g4eDensePlan N L tower))
    (hgap : 2*(g4eTotal a q L (g4eDensePlan N L tower)*((p-1)*(time*(g4dTopParams tower).d))) <
      N*g4eKeep a q L (g4eDensePlan N L tower))
    (hH : g4dRealSize (N*L) tower ≤ (g4dTopParams tower).H) (hw : 1 ≤ (g4dTopParams tower).w)
    (hprime : 2 ≤ p) (hfermat : g6FermatIndicator p)
    (hs : g6MachineScope (g4dRealSize (N*L) tower) M) (htime : g6MachineDepth M ≤ time) :
    ∃ l, l ∈ g4dDenseLaw a q L N tower ∧
      g4eSupported a q L N (g4dBaseDecode N L) (g4eDensePlan N L tower) l ∧
      (p-1)*(time*(g4dTopParams tower).d) < g4FreeCount l.survivors ∧
      ∃ b, b.length = g4FreeCount l.survivors ∧
        ¬ ((g6MachineCount (l.val b) M % (p : Int) ≠ 0) ↔ g6EmptyExists N L l b) := by
  let B := g4dRealSize (N*L) tower
  let d := (g4dTopParams tower).d
  let D := (p-1)*(time*d)
  have hF : (g6BitFamily B).length ≤ (g4dTopParams tower).H := by rw [g6_bit_family_length]; exact hH
  obtain ⟨l,hl,hpos,hR,hcert⟩ := g4e_dense_joint_witness a q L N D tower hp ha hq hmarg hqpos hL hB hc hbudget
    hden hquarter hmean hgap (g6BitFamily B) hF (g6_bit_family_width B _ hw)
  have hbits := g6_bit_certificates B (g4FreeCount l.survivors) d l.val hcert
  obtain ⟨b,hb,he⟩ := g6_machine_mod_witness B (g4FreeCount l.survivors) d time p hprime hfermat l.val M hs htime hR hbits
  refine ⟨l,hl,hpos,hR,b,hb,?_⟩
  intro hagree
  have htarget := g6_dense_empty_or a q L N tower l hl b hb
  apply he
  apply g3b_bool_eq
  constructor
  · intro h
    exact htarget.mp (hagree.mp (of_decide_eq_true h))
  · intro h
    exact decide_eq_true (hagree.mpr (htarget.mpr h))

#print axioms g6_embed_compose
#print axioms g6_embed_or
#print axioms g6_or_read
#print axioms g6_real_size_base_le
#print axioms g6_survive_fits
#print axioms g6_fits_trans
#print axioms g6_fits_refl
#print axioms g6_base_history_mask
#print axioms g6_fits_read
#print axioms g6_free_read
#print axioms g6_row_empty_iff
#print axioms g6_dense_empty_or
#print axioms g6_sum_append
#print axioms g6_sum_map
#print axioms g6_sum_congr
#print axioms g6_sum_scale
#print axioms g6_sum_zero
#print axioms g6_sum_lambda
#print axioms g6_lambda_congr
#print axioms g6_lambda_zero
#print axioms g6_lambda_const
#print axioms g6_cylinder_cancel
#print axioms g6_disjoint_count
#print axioms g6_tree_cancel
#print axioms g6_or_lambda
#print axioms g6_trace_shape
#print axioms g6_conj_cons
#print axioms g6_trace_cons_count
#print axioms g6_trace_count
#print axioms g6_bit_family_length
#print axioms g6_bit_family_width
#print axioms g6_bit_eval
#print axioms g6_bit_certificates
#print axioms g6_conj_tree
#print axioms g6_trace_trees
#print axioms g6_machine_trees
#print axioms g6_and_depth
#print axioms g6_and_count
#print axioms g6_product_depth
#print axioms g6_product_count
#print axioms g6_power_depth
#print axioms g6_power_count
#print axioms g6_tree_sum_cancel
#print axioms g6_mod_multiple
#print axioms g6_lambda_congr_mod
#print axioms g6_no_unit_multiple
#print axioms g6_scan_mod
#print axioms g6_mod_witness
#print axioms g6_machine_power_witness
#print axioms g6_machine_mod_witness
#print axioms g6_dense_finite_mod_error

end GlobalSingletonEncoding


/-! G6b1: bounded operational machines, finite string routing and exact
Fermat residue certificates. A configuration transition table is an
interface to a standard clocked machine, not a parser for machine codes.
The real infinite oracle extension and the universal prime theorem remain
separate analytic obligations. -/
namespace GlobalSingletonEncoding

/-- Congruence of powers by induction, using only core integer arithmetic. -/
theorem g6b_pow_residue (p x y : Int) (h : x % p = y % p) : ∀ k : Nat,
    x^k % p = y^k % p
  | 0 => by simp only [Int.pow_zero]
  | k+1 => by
    rw [Int.pow_succ,Int.pow_succ,Int.mul_emod (x^k) x p,Int.mul_emod (y^k) y p,
      g6b_pow_residue p x y h k,h]

/-- A finite, decidable certificate, not a presumed primality oracle. -/
def g6bFermatCheck (p : Nat) : Bool :=
  decide (2 ≤ p) && (digitAlphabet p).all (fun r =>
    decide ((r : Int)^(p-1) % (p : Int) = g6I (decide (r ≠ 0))))

theorem g6b_fermat_check_ge (p : Nat) (h : g6bFermatCheck p = true) : 2 ≤ p := by
  unfold g6bFermatCheck at h
  exact of_decide_eq_true ((tc2_and_spec _ _).mp h).1

theorem g6b_fermat_check_sound (p : Nat) (h : g6bFermatCheck p = true) : g6FermatIndicator p := by
  have hp := g6b_fermat_check_ge p h
  intro c
  let r := (c % (p : Int)).toNat
  have hn : 0 ≤ c % (p : Int) := Int.emod_nonneg c (by omega)
  have hl : c % (p : Int) < (p : Int) := Int.emod_lt_of_pos c (by omega)
  have hr : (r : Int) = c % (p : Int) := by dsimp [r]; omega
  have hlt : r < p := by omega
  unfold g6bFermatCheck at h
  have ha := (tc2_and_spec _ _).mp h
  have hall : ∀ x, x ∈ digitAlphabet p →
      decide ((x : Int)^(p-1) % (p : Int) = g6I (decide (x ≠ 0))) = true :=
    (tc2_all_spec _ _).mp ha.2
  have hv : (r : Int)^(p-1) % (p : Int) = g6I (decide (r ≠ 0)) :=
    of_decide_eq_true (hall r ((digitAlphabet_mem p r).mpr hlt))
  have hmod : c % (p : Int) = (r : Int) % (p : Int) := by rw [hr,Int.emod_emod]
  rw [g6b_pow_residue _ _ _ hmod (p-1),hv]
  have hb : decide (r ≠ 0) = decide (c % (p : Int) ≠ 0) := by
    apply g3b_bool_eq
    constructor
    · intro he
      have hne : r ≠ 0 := of_decide_eq_true he
      exact decide_eq_true (by omega)
    · intro he
      have hne : c % (p : Int) ≠ 0 := of_decide_eq_true he
      exact decide_eq_true (by omega)
  rw [hb]

-- These concrete checks reduce in the ordinary kernel. No native evaluation.
theorem g6b_fermat_two : g6FermatIndicator 2 := g6b_fermat_check_sound 2 (by decide)
theorem g6b_fermat_three : g6FermatIndicator 3 := g6b_fermat_check_sound 3 (by decide)
theorem g6b_fermat_five : g6FermatIndicator 5 := g6b_fermat_check_sound 5 (by decide)
theorem g6b_fermat_seven : g6FermatIndicator 7 := g6b_fermat_check_sound 7 (by decide)
theorem g6b_fermat_eleven : g6FermatIndicator 11 := g6b_fermat_check_sound 11 (by decide)
theorem g6b_fermat_reject_four : g6bFermatCheck 4 = false := by decide

/-! A string catalog in exact list order. Indices are actual dense IDs.
Fixed strings need not be stored in the variable catalog. -/
abbrev G6BWord := List Bool

def g6bAt {α : Type} : Nat → List α → Option α
  | _, [] => none
  | 0, x::_ => some x
  | i+1, _::xs => g6bAt i xs

def g6bIndex (q : G6BWord) : List G6BWord → Option Nat
  | [] => none
  | x::xs => if q=x then some 0 else (g6bIndex q xs).map Nat.succ

theorem g6b_at_bound {α : Type} : ∀ i (xs : List α) x,
    g6bAt i xs = some x → i < xs.length
  | i,[],_,h => by cases i <;> cases h
  | 0,_::_,_,_ => by simp only [List.length_cons]; omega
  | i+1,_::xs,x,h => by
    have hi := g6b_at_bound i xs x h
    simp only [List.length_cons]; omega

theorem g6b_at_exists {α : Type} : ∀ i (xs : List α),
    i < xs.length → ∃ x, g6bAt i xs = some x
  | i,[],h => False.elim (Nat.not_lt_zero i h)
  | 0,x::_,_ => ⟨x,rfl⟩
  | i+1,_::xs,h => g6b_at_exists i xs (by simp only [List.length_cons] at h; omega)

theorem g6b_at_mem {α : Type} : ∀ i (xs : List α) x, g6bAt i xs = some x → x ∈ xs
  | i,[],_,h => by cases i <;> cases h
  | 0,y::ys,x,h => by
    have he : y=x := Option.some.inj h
    subst x; exact List.Mem.head ys
  | i+1,y::ys,x,h => List.mem_cons_of_mem y (g6b_at_mem i ys x h)

theorem g6b_index_sound (q : G6BWord) : ∀ xs i,
    g6bIndex q xs = some i → g6bAt i xs = some q
  | [],_,h => by cases h
  | x::xs,i,h => by
    by_cases he : q=x
    · have hi : some 0 = some i := by simpa only [g6bIndex,ite_eq_left he] using h
      have hz := Option.some.inj hi
      subst i; subst x; rfl
    · cases hf : g6bIndex q xs with
      | none => simp only [g6bIndex,ite_eq_right he,hf,Option.map] at h; cases h
      | some k =>
        have hi : some (k+1) = some i := by simpa only [g6bIndex,ite_eq_right he,hf,Option.map] using h
        have hz := Option.some.inj hi
        subst i
        exact g6b_index_sound q xs k hf

theorem g6b_index_at (q : G6BWord) : ∀ xs i, xs.Nodup →
    g6bAt i xs = some q → g6bIndex q xs = some i
  | [],i,_,h => by cases i <;> cases h
  | x::xs,0,_,h => by
    have he : x=q := Option.some.inj h
    subst x
    simp only [g6bIndex,ite_true]
  | x::xs,i+1,hn,h => by
    have hd := List.nodup_cons.mp hn
    have he : q ≠ x := by
      intro eq; subst q
      exact hd.1 (g6b_at_mem i xs x h)
    simp only [g6bIndex,ite_eq_right he,g6b_index_at q xs i hd.2 h,Option.map]

theorem g6b_at_map {α β : Type} (f : α → β) : ∀ i (xs : List α) x,
    g6bAt i xs = some x → g6bAt i (xs.map f) = some (f x)
  | i,[],_,h => by cases i <;> cases h
  | 0,y::_,x,h => by
    have he : y=x := Option.some.inj h
    subst x; rfl
  | i+1,_::xs,x,h => g6b_at_map f i xs x h

theorem g6b_at_append {α : Type} : ∀ i (xs ys : List α) x,
    g6bAt i xs = some x → g6bAt i (xs++ys) = some x
  | i,[],_,_,h => by cases i <;> cases h
  | 0,y::_,_,x,h => by
    have he : y=x := Option.some.inj h
    subst x; rfl
  | i+1,_::xs,ys,x,h => g6b_at_append i xs ys x h

theorem g6b_at_append_right {α : Type} : ∀ (xs ys : List α) i x,
    g6bAt i ys = some x → g6bAt (xs.length+i) (xs++ys) = some x
  | [],_,i,_,h => by simpa only [List.length_nil,Nat.zero_add,List.nil_append] using h
  | z::xs,ys,i,x,h => by
    have he : (z::xs).length+i = (xs.length+i)+1 := by simp only [List.length_cons]; omega
    rw [he]
    exact g6b_at_append_right xs ys i x h

inductive G6BRoute where
  | fixed (value : Bool)
  | bit (id : Nat)

def g6bRoute (catalog : List G6BWord) (fixedBits : G6BWord → Bool) (q : G6BWord) : G6BRoute :=
  match g6bIndex q catalog with
  | none => .fixed (fixedBits q)
  | some i => .bit i

def g6bRouteEval (v : Nat → Bool) : G6BRoute → Bool
  | .fixed b => b
  | .bit i => v i

def g6bOracle (catalog : List G6BWord) (fixedBits : G6BWord → Bool) (v : Nat → Bool) : G6BWord → Bool :=
  fun q => g6bRouteEval v (g6bRoute catalog fixedBits q)

def g6bRouteOK (B : Nat) (route : G6BWord → G6BRoute) : Prop :=
  ∀ q i, route q = .bit i → i < B

theorem g6b_route_ok (catalog : List G6BWord) (fixedBits : G6BWord → Bool) :
    g6bRouteOK catalog.length (g6bRoute catalog fixedBits) := by
  intro q i h
  cases he : g6bIndex q catalog with
  | none => simp only [g6bRoute,he] at h; cases h
  | some j =>
    have hh : G6BRoute.bit j = G6BRoute.bit i := by simpa only [g6bRoute,he] using h
    have hi : j=i := G6BRoute.bit.inj hh
    subst j
    exact g6b_at_bound i catalog q (g6b_index_sound q catalog i he)

theorem g6b_oracle_at (catalog : List G6BWord) (fixedBits : G6BWord → Bool) (v : Nat → Bool)
    (hn : catalog.Nodup) (i : Nat) (q : G6BWord) (h : g6bAt i catalog = some q) :
    g6bOracle catalog fixedBits v q = v i := by
  simp only [g6bOracle,g6bRoute,g6b_index_at q catalog i hn h,g6bRouteEval]

theorem g6b_oracle_fixed (catalog : List G6BWord) (fixedBits : G6BWord → Bool) (v : Nat → Bool)
    (q : G6BWord) (h : g6bIndex q catalog = none) : g6bOracle catalog fixedBits v q = fixedBits q := by
  simp only [g6bOracle,g6bRoute,h,g6bRouteEval]

/-! Concrete bit-string naming, LSB-first within each coordinate. This is
just a bijection on the strings of each length, not a change in GI1. -/
def g6bBits : Nat → Nat → G6BWord
  | 0,_ => []
  | n+1,x => decide (x%2=1)::g6bBits n (x/2)

def g6bValue : G6BWord → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*g6bValue bs

theorem g6b_bits_length : ∀ n x, (g6bBits n x).length = n
  | 0,_ => rfl
  | n+1,x => by simp only [g6bBits,List.length_cons,g6b_bits_length n (x/2)]

theorem g6b_bits_roundtrip : ∀ n x, x < 2^n → g6bValue (g6bBits n x) = x
  | 0,x,h => by
    have he : x=0 := by change x<1 at h; omega
    subst x; rfl
  | n+1,x,h => by
    have hd : x/2 < 2^n := by rw [Nat.pow_succ] at h; omega
    have ht := g6b_bits_roundtrip n (x/2) hd
    by_cases he : x%2=1
    · simp only [g6bBits,g6bValue,decide_eq_true he,reduceIte,ht] <;> omega
    · have hf : decide (x%2=1) = false := by
        cases hb : decide (x%2=1) with
        | false => rfl
        | true => exact False.elim (he (of_decide_eq_true hb))
      simp only [g6bBits,g6bValue,hf,Bool.false_eq_true,reduceIte,ht] <;> omega

theorem g6b_bits_injective (n x y : Nat) (hx : x < 2^n) (hy : y < 2^n)
    (he : g6bBits n x = g6bBits n y) : x=y := by
  have hh := congrArg g6bValue he
  rwa [g6b_bits_roundtrip n x hx,g6b_bits_roundtrip n y hy] at hh

def g6bBaseName (m : Nat) (p : RCAddress) : G6BWord := false::(g6bBits m p.1 ++ g6bBits m p.2)
def g6bEvenName (row : G6BWord) (a : Nat) : G6BWord := row ++ g6bBits row.length a

theorem g6b_base_name_length (m : Nat) (p : RCAddress) : (g6bBaseName m p).length = 2*m+1 := by
  simp only [g6bBaseName,List.length_cons,List.length_append,g6b_bits_length]; omega

theorem g6b_even_name_length (row : G6BWord) (a : Nat) : (g6bEvenName row a).length = 2*row.length := by
  simp only [g6bEvenName,List.length_append,g6b_bits_length]; omega

/-- Rows are named by their layer index and row index. The list is built
from the actual dense row order, never from a second numbering. -/
def g6bHeight : G4DDenseTower → Nat
  | .base _ => 0
  | .push prior _ => g6bHeight prior+1

def g6bCatalog (m : Nat) (rowName : Nat → Nat → G6BWord) : G4DDenseTower → List G6BWord
  | .base _ => (g4dRows 0 (uniformMarkerDomains (2^m) (2^m))).map (g6bBaseName m)
  | .push prior p => g6bCatalog m rowName prior ++ (g4dRows 0 p.ds).map
      (fun x => g6bEvenName (rowName (g6bHeight prior) x.1) x.2)

theorem g6b_catalog_length (m : Nat) (rowName : Nat → Nat → G6BWord) : ∀ tower,
    (g6bCatalog m rowName tower).length = g4dRealSize (2^m*2^m) tower
  | .base _ => by
    simp only [g6bCatalog,g4dRealSize,List.length_map,g4d_rows_length,g4d_uniform_sum]
  | .push prior p => by
    simp only [g6bCatalog,g4dRealSize,List.length_append,List.length_map,g6b_catalog_length m rowName prior]

theorem g6b_find_read (fallback : RCAddress) : ∀ (ps : List RCAddress) off i p,
    g6bAt i ps = some p → g4dFind fallback (off+i) (g4dNumber off ps) = p
  | [],_,i,_,h => by cases i <;> cases h
  | x::xs,off,0,p,h => by
    have he : x=p := Option.some.inj h
    subst p
    simp only [Nat.add_zero,g4dNumber,g4dFind,ite_true]
  | x::xs,off,i+1,p,h => by
    have hn : off+(i+1) ≠ off := by omega
    simp only [g4dNumber,g4dFind,ite_eq_right hn]
    rw [show off+(i+1) = (off+1)+i by omega]
    exact g6b_find_read fallback xs (off+1) i p h

theorem g6b_base_catalog_at (m : Nat) (rowName : Nat → Nat → G6BWord) : ∀ tower i,
    i < 2^m*2^m → g6bAt i (g6bCatalog m rowName tower) = some (g6bBaseName m (g4dBaseDecode (2^m) (2^m) i))
  | .base _,i,h => by
    let ps := g4dRows 0 (uniformMarkerDomains (2^m) (2^m))
    have hl : ps.length = 2^m*2^m := by dsimp [ps]; rw [g4d_rows_length,g4d_uniform_sum]
    obtain ⟨p,hp⟩ := g6b_at_exists i ps (by rw [hl]; exact h)
    have he : g4dBaseDecode (2^m) (2^m) i = p := by
      simpa only [Nat.zero_add,g4dBaseDecode,g4dDenseEntries,ps] using g6b_find_read (2^m,0) ps 0 i p hp
    rw [he]
    exact g6b_at_map (g6bBaseName m) i ps p hp
  | .push prior p,i,h => g6b_at_append i (g6bCatalog m rowName prior) _ _ (g6b_base_catalog_at m rowName prior i h)

theorem g6b_upper_catalog_at (m : Nat) (rowName : Nat → Nat → G6BWord) (prior : G4DDenseTower)
    (p : G4DDenseLayer) (i : Nat) (address : RCAddress) (h : g6bAt i (g4dRows 0 p.ds) = some address) :
    g6bAt (g4dRealSize (2^m*2^m) prior+i) (g6bCatalog m rowName (.push prior p)) =
      some (g6bEvenName (rowName (g6bHeight prior) address.1) address.2) := by
  have he := g6b_at_map (fun x : RCAddress => g6bEvenName (rowName (g6bHeight prior) x.1) x.2) i _ address h
  have hh := g6b_at_append_right (g6bCatalog m rowName prior) _ i _ he
  simpa only [g6bCatalog,g6b_catalog_length] using hh

/-! Bounded configuration semantics: halt is observed even at clock zero;
non-halt actions consume one unit. Two nondeterministic transitions are
two distinct choices, regardless of whether their configurations coincide. -/
inductive G6BAction (σ : Type) where
  | halt (ok : Bool)
  | step (next : σ)
  | fork (left right : σ)
  | ask (q : G6BWord) (lo hi : σ)

def g6bCount {σ : Type} (step : σ → G6BAction σ) (A : G6BWord → Bool) : Nat → σ → Int
  | 0,c => match step c with
    | .halt b => g6I b
    | _ => 0
  | t+1,c => match step c with
    | .halt b => g6I b
    | .step d => g6bCount step A t d
    | .fork l r => g6bCount step A t l + g6bCount step A t r
    | .ask q l r => if A q then g6bCount step A t r else g6bCount step A t l

def g6bUnroll {σ : Type} (step : σ → G6BAction σ) (route : G6BWord → G6BRoute) : Nat → σ → G6Machine
  | 0,c => match step c with
    | .halt b => .halt b
    | _ => .halt false
  | t+1,c => match step c with
    | .halt b => .halt b
    | .step d => g6bUnroll step route t d
    | .fork l r => .choice (g6bUnroll step route t l) (g6bUnroll step route t r)
    | .ask q l r => match route q with
      | .fixed b => if b then g6bUnroll step route t r else g6bUnroll step route t l
      | .bit i => .query i (g6bUnroll step route t l) (g6bUnroll step route t r)

theorem g6b_unroll_count {σ : Type} (step : σ → G6BAction σ) (route : G6BWord → G6BRoute)
    (v : Nat → Bool) : ∀ t c,
    g6MachineCount v (g6bUnroll step route t c) = g6bCount step (fun q => g6bRouteEval v (route q)) t c
  | 0,c => by cases h : step c <;> simp only [g6bUnroll,g6bCount,h,g6MachineCount] <;> rfl
  | t+1,c => by
    cases h : step c with
    | halt b => simp only [g6bUnroll,g6bCount,h,g6MachineCount]
    | step d => simpa only [g6bUnroll,g6bCount,h] using g6b_unroll_count step route v t d
    | fork l r => simp only [g6bUnroll,g6bCount,h,g6MachineCount,g6b_unroll_count step route v t l,g6b_unroll_count step route v t r]
    | ask q l r =>
      cases hr : route q with
      | fixed b => cases b <;> simp only [g6bUnroll,g6bCount,h,hr,g6bRouteEval,Bool.false_eq_true,reduceIte,g6b_unroll_count step route v t l,g6b_unroll_count step route v t r]
      | bit i => simp only [g6bUnroll,g6bCount,h,hr,g6bRouteEval,g6MachineCount,g6b_unroll_count step route v t l,g6b_unroll_count step route v t r]

theorem g6b_unroll_depth {σ : Type} (step : σ → G6BAction σ) (route : G6BWord → G6BRoute) : ∀ t c,
    g6MachineDepth (g6bUnroll step route t c) ≤ t
  | 0,c => by cases h : step c <;> simp only [g6bUnroll,h,g6MachineDepth,Nat.le_refl]
  | t+1,c => by
    cases h : step c with
    | halt b => simpa only [g6bUnroll,h,g6MachineDepth] using (Nat.zero_le (t+1))
    | step d =>
      simp only [g6bUnroll,h]
      exact Nat.le_trans (g6b_unroll_depth step route t d) (Nat.le_succ t)
    | fork l r =>
      have hl := g6b_unroll_depth step route t l
      have hr := g6b_unroll_depth step route t r
      simp only [g6bUnroll,h,g6MachineDepth]
      by_cases he : g6MachineDepth (g6bUnroll step route t l) ≤ g6MachineDepth (g6bUnroll step route t r)
      · rw [Nat.max_eq_right he]; omega
      · rw [Nat.max_eq_left (by omega)]; omega
    | ask q l r =>
      have hl := g6b_unroll_depth step route t l
      have hr := g6b_unroll_depth step route t r
      cases he : route q with
      | fixed b =>
        cases b <;> simp only [g6bUnroll,h,he,Bool.false_eq_true,reduceIte] <;>
          first | exact Nat.le_trans hl (Nat.le_succ t) | exact Nat.le_trans hr (Nat.le_succ t)
      | bit i =>
        simp only [g6bUnroll,h,he,g6MachineDepth]
        by_cases hh : g6MachineDepth (g6bUnroll step route t l) ≤ g6MachineDepth (g6bUnroll step route t r)
        · rw [Nat.max_eq_right hh]; omega
        · rw [Nat.max_eq_left (by omega)]; omega

theorem g6b_unroll_scope {σ : Type} (step : σ → G6BAction σ) (route : G6BWord → G6BRoute)
    (B : Nat) (hroute : g6bRouteOK B route) : ∀ t c, g6MachineScope B (g6bUnroll step route t c)
  | 0,c => by cases h : step c <;> simp only [g6bUnroll,h,g6MachineScope]
  | t+1,c => by
    cases h : step c with
    | halt b => simp only [g6bUnroll,h,g6MachineScope]
    | step d => simpa only [g6bUnroll,h] using g6b_unroll_scope step route B hroute t d
    | fork l r =>
      simp only [g6bUnroll,h,g6MachineScope]
      exact ⟨g6b_unroll_scope step route B hroute t l,g6b_unroll_scope step route B hroute t r⟩
    | ask q l r =>
      cases he : route q with
      | fixed b =>
        cases b <;> simp only [g6bUnroll,h,he,Bool.false_eq_true,reduceIte] <;>
          first | exact g6b_unroll_scope step route B hroute t l | exact g6b_unroll_scope step route B hroute t r
      | bit i =>
        simp only [g6bUnroll,h,he,g6MachineScope]
        exact ⟨hroute q i he,g6b_unroll_scope step route B hroute t l,g6b_unroll_scope step route B hroute t r⟩

/-! The query window is a property of the actual transition semantics.
It is sufficient for freezing all possible clocked computations. -/
def g6bWindowOK {σ : Type} (step : σ → G6BAction σ) (W : Nat) : Nat → σ → Prop
  | 0,_ => True
  | t+1,c => match step c with
    | .halt _ => True
    | .step d => g6bWindowOK step W t d
    | .fork l r => g6bWindowOK step W t l ∧ g6bWindowOK step W t r
    | .ask q l r => q.length ≤ W ∧ g6bWindowOK step W t l ∧ g6bWindowOK step W t r

theorem g6b_freeze_count {σ : Type} (step : σ → G6BAction σ) (A C : G6BWord → Bool) (W : Nat)
    (he : ∀ q, q.length ≤ W → A q=C q) : ∀ t c,
    g6bWindowOK step W t c → g6bCount step A t c = g6bCount step C t c
  | 0,c,_ => by cases h : step c <;> simp only [g6bCount,h]
  | t+1,c,hwin => by
    cases h : step c with
    | halt b => simp only [g6bCount,h]
    | step d =>
      simp only [g6bWindowOK,h] at hwin
      simpa only [g6bCount,h] using g6b_freeze_count step A C W he t d hwin
    | fork l r =>
      simp only [g6bWindowOK,h] at hwin
      simp only [g6bCount,h,g6b_freeze_count step A C W he t l hwin.1,g6b_freeze_count step A C W he t r hwin.2]
    | ask q l r =>
      simp only [g6bWindowOK,h] at hwin
      simp only [g6bCount,h,he q hwin.1,g6b_freeze_count step A C W he t l hwin.2.1,g6b_freeze_count step A C W he t r hwin.2.2]

/-! The same machine supplies a signed DNF kernel and a counting tree.
The DNF only tests existence; the counting tree retains multiplicity. -/
theorem g6b_sum_nonneg (v : Nat → Bool) : ∀ ts : List G3BConj, 0 ≤ g6Sum (fun t => g6I (g3bConj v t)) ts
  | [] => Int.le_refl 0
  | t::ts => by
    have h := g6b_sum_nonneg v ts
    change 0 ≤ g6I (g3bConj v t)+g6Sum (fun z => g6I (g3bConj v z)) ts
    cases g3bConj v t with
    | false =>
      change 0 ≤ (0 : Int) + g6Sum (fun z => g6I (g3bConj v z)) ts
      rwa [Int.zero_add]
    | true =>
      change 0 ≤ (1 : Int) + g6Sum (fun z => g6I (g3bConj v z)) ts
      omega

theorem g6b_any_positive (v : Nat → Bool) : ∀ ts : List G3BConj,
    g3bEval v ts = true ↔ 0 < g6Sum (fun t => g6I (g3bConj v t)) ts
  | [] => by simp only [g3bEval,List.any_nil,g6Sum] <;> decide
  | t::ts => by
    have ih := g6b_any_positive v ts
    have hn := g6b_sum_nonneg v ts
    change (g3bConj v t || g3bEval v ts) = true ↔ 0 < g6I (g3bConj v t)+g6Sum (fun z => g6I (g3bConj v z)) ts
    cases g3bConj v t with
    | false =>
      change g3bEval v ts = true ↔ 0 < (0 : Int) + g6Sum (fun z => g6I (g3bConj v z)) ts
      rwa [Int.zero_add]
    | true =>
      change true = true ↔ 0 < (1 : Int) + g6Sum (fun z => g6I (g3bConj v z)) ts
      exact ⟨fun _ => by omega, fun _ => rfl⟩

def g6bKernelDNF {σ : Type} (step : σ → G6BAction σ) (route : G6BWord → G6BRoute) (t : Nat) (c : σ) : G3BDNF :=
  g6Traces (g6bUnroll step route t c)

theorem g6b_kernel_eval {σ : Type} (step : σ → G6BAction σ) (route : G6BWord → G6BRoute)
    (v : Nat → Bool) (t : Nat) (c : σ) :
    g3bEval v (g6bKernelDNF step route t c) = true ↔
      0 < g6bCount step (fun q => g6bRouteEval v (route q)) t c := by
  unfold g6bKernelDNF
  rw [g6b_any_positive,← g6_trace_count,g6b_unroll_count]

theorem g6b_kernel_shape {σ : Type} (step : σ → G6BAction σ) (route : G6BWord → G6BRoute)
    (B t : Nat) (c : σ) (hroute : g6bRouteOK B route) :
    g3bWidth (g6bKernelDNF step route t c) t ∧
      ∀ term, term ∈ g6bKernelDNF step route t c → ∀ lit, lit ∈ term → lit.1 < B := by
  have hs := g6b_unroll_scope step route B hroute t c
  have hd := g6b_unroll_depth step route t c
  refine ⟨?_,?_⟩
  · intro term hm
    exact Nat.le_trans (g6_trace_shape B (g6bUnroll step route t c) term hs hm).1 hd
  · intro term hm
    exact (g6_trace_shape B (g6bUnroll step route t c) term hs hm).2

/-- The old finite witness theorem is now usable at each concretely checked
modulus, without a separately supplied universal arithmetic hypothesis.
For a general fixed prime the Boolean check still needs a proof. -/
theorem g6b_checked_mod_witness {σ : Type} (step : σ → G6BAction σ) (catalog : List G6BWord)
    (fixedBits : G6BWord → Bool) (n d t p : Nat) (c : σ) (hcheck : g6bFermatCheck p = true)
    (v : List Bool → Nat → Bool) (hgap : (p-1)*(t*d) < n)
    (hbits : ∀ i, i < catalog.length → ∃ T, g3TreeOK n d (fun b => v b i) T) :
    ∃ b, b.length=n ∧ decide (g6bCount step (g6bOracle catalog fixedBits (v b)) t c % (p : Int) ≠ 0) ≠ g6Or b := by
  let route := g6bRoute catalog fixedBits
  let M := g6bUnroll step route t c
  obtain ⟨b,hb,hm⟩ := g6_machine_mod_witness catalog.length n d t p (g6b_fermat_check_ge p hcheck)
    (g6b_fermat_check_sound p hcheck) v M (g6b_unroll_scope step route catalog.length (g6b_route_ok catalog fixedBits) t c)
    (g6b_unroll_depth step route t c) hgap hbits
  refine ⟨b,hb,?_⟩
  have he : g6MachineCount (v b) M = g6bCount step (g6bOracle catalog fixedBits (v b)) t c :=
    g6b_unroll_count step route (v b) t c
  rwa [he] at hm

/-! Bounds and absence of collisions for the actual dense naming order. -/
theorem g6b_rows_member : ∀ ds start (p : RCAddress), p ∈ g4dRows start ds →
    start ≤ p.1 ∧ p.1 < start+ds.length ∧ p.2 ∈ markerDomain ds (p.1-start)
  | [],_,_,h => False.elim (List.not_mem_nil h)
  | d::ds,start,p,h => by
    rcases List.mem_append.mp h with hl | hr
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp hl
      subst p
      refine ⟨Nat.le_refl _,?_,?_⟩
      · simp only [List.length_cons]; omega
      · simpa only [Nat.sub_self,markerDomain] using ha
    · obtain ⟨hl,hh,ha⟩ := g6b_rows_member ds (start+1) p hr
      refine ⟨by omega,by simp only [List.length_cons]; omega,?_⟩
      have he : p.1-start = (p.1-(start+1))+1 := by omega
      rw [he]
      exact ha

theorem g6b_map_nodup {α β : Type} (f : α → β) : ∀ xs : List α, xs.Nodup →
    (∀ x, x ∈ xs → ∀ y, y ∈ xs → f x=f y → x=y) → (xs.map f).Nodup
  | [],_,_ => List.nodup_nil
  | x::xs,hn,hi => by
    have hd := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_,g6b_map_nodup f xs hd.2 (fun u hu v hv => hi u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    have hyx := hi y (List.mem_cons_of_mem _ hy) x (List.Mem.head _) he
    subst y; exact hd.1 hy

theorem g6b_rows_nodup : ∀ ds start, markerND ds → (g4dRows start ds).Nodup
  | [],_,_ => List.nodup_nil
  | d::ds,start,hn => by
    change ((d.map (fun a => (start,a))) ++ g4dRows (start+1) ds).Nodup
    apply nodup_append_disjoint
    · exact g6b_map_nodup (fun a => (start,a)) d hn.1 (fun _ _ _ _ h => congrArg Prod.snd h)
    · exact g6b_rows_nodup ds (start+1) hn.2
    · intro p hp hq
      obtain ⟨a,_,he⟩ := List.mem_map.mp hp
      subst p
      have hb := (g6b_rows_member ds (start+1) (start,a) hq).1
      omega

theorem g6b_split_append {α : Type} : ∀ (x y u v : List α),
    x.length=y.length → x++u=y++v → x=y ∧ u=v
  | [],[],u,v,_,he => ⟨rfl,he⟩
  | [],_::_,_,_,h,_ => False.elim (Nat.succ_ne_zero _ h.symm)
  | _::_,[],_,_,h,_ => False.elim (Nat.succ_ne_zero _ h)
  | a::as,b::bs,u,v,hl,he => by
    have hh : a::(as++u)=b::(bs++v) := he
    obtain ⟨hab,ht⟩ := List.cons.inj hh
    obtain ⟨hs,hv⟩ := g6b_split_append as bs u v (Nat.succ.inj hl) ht
    exact ⟨by rw [hab,hs],hv⟩

theorem g6b_base_name_inj (m : Nat) (x y : RCAddress)
    (hx : x.1<2^m ∧ x.2<2^m) (hy : y.1<2^m ∧ y.2<2^m)
    (he : g6bBaseName m x = g6bBaseName m y) : x=y := by
  change false::(g6bBits m x.1 ++ g6bBits m x.2) = false::(g6bBits m y.1 ++ g6bBits m y.2) at he
  have hh := (List.cons.inj he).2
  obtain ⟨hr,ha⟩ := g6b_split_append (g6bBits m x.1) (g6bBits m y.1) (g6bBits m x.2) (g6bBits m y.2)
    (by rw [g6b_bits_length,g6b_bits_length]) hh
  exact Prod.ext (g6b_bits_injective m _ _ hx.1 hy.1 hr) (g6b_bits_injective m _ _ hx.2 hy.2 ha)

theorem g6b_even_name_inj (x y : G6BWord) (a b : Nat)
    (ha : a<2^x.length) (hb : b<2^y.length)
    (he : g6bEvenName x a = g6bEvenName y b) : x=y ∧ a=b := by
  have hl := congrArg List.length he
  rw [g6b_even_name_length,g6b_even_name_length] at hl
  have hs : x.length=y.length := by omega
  obtain ⟨hr,hb'⟩ := g6b_split_append x y (g6bBits x.length a) (g6bBits y.length b) hs he
  subst y
  exact ⟨rfl,g6b_bits_injective x.length _ _ ha hb hb'⟩

theorem g6b_uniform_row_bounds (N L : Nat) (p : RCAddress)
    (h : p ∈ g4dRows 0 (uniformMarkerDomains L N)) : p.1<N ∧ p.2<L := by
  have hh := g6b_rows_member (uniformMarkerDomains L N) 0 p h
  have hr : p.1<N := by simpa only [uniform_marker_length,Nat.zero_add] using hh.2.1
  have ha := hh.2.2
  rw [Nat.sub_zero,g4d_uniform_domain L N p.1 hr] at ha
  exact ⟨hr,(digitAlphabet_mem L p.2).mp ha⟩

theorem g6b_base_decode_bounds (N L i : Nat) (hi : i<N*L) :
    (g4dBaseDecode N L i).1<N ∧ (g4dBaseDecode N L i).2<L := by
  let ps := g4dRows 0 (uniformMarkerDomains L N)
  have hl : ps.length=N*L := by dsimp [ps]; rw [g4d_rows_length,g4d_uniform_sum]
  obtain ⟨p,hp⟩ := g6b_at_exists i ps (by rw [hl]; exact hi)
  have he : g4dBaseDecode N L i=p := by
    simpa only [Nat.zero_add,g4dBaseDecode,g4dDenseEntries,ps] using g6b_find_read (N,0) ps 0 i p hp
  rw [he]
  exact g6b_uniform_row_bounds N L p (g6b_at_mem i ps p hp)

/-- A row label belongs to its actual even-length interval. Distinct rows
in a stage have distinct first halves, and their address suffixes fit.
The previous catalog has disjoint lengths from the new even rows. -/
def g6bCatalogOK (m : Nat) (rowName : Nat → Nat → G6BWord) : G4DDenseTower → Prop
  | .base _ => True
  | .push prior p => g6bCatalogOK m rowName prior ∧ markerND p.ds ∧
      (∀ r a, r<p.ds.length → a ∈ markerDomain p.ds r → a<2^(rowName (g6bHeight prior) r).length) ∧
      (∀ r j, r<p.ds.length → j<p.ds.length → rowName (g6bHeight prior) r=rowName (g6bHeight prior) j → r=j) ∧
      (∀ q, q ∈ g6bCatalog m rowName prior → ∀ r, r<p.ds.length → q.length ≠ 2*(rowName (g6bHeight prior) r).length)

theorem g6b_catalog_nodup (m : Nat) (rowName : Nat → Nat → G6BWord) : ∀ tower,
    g6bCatalogOK m rowName tower → (g6bCatalog m rowName tower).Nodup
  | .base _,_ => by
    apply g6b_map_nodup
    · exact g6b_rows_nodup _ _ (uniform_marker_nd (2^m) (2^m))
    · intro x hx y hy he
      exact g6b_base_name_inj m x y (g6b_uniform_row_bounds _ _ x hx) (g6b_uniform_row_bounds _ _ y hy) he
  | .push prior p,h => by
    obtain ⟨hprior,hnd,haddr,hinj,hdis⟩ := h
    let f := fun x : RCAddress => g6bEvenName (rowName (g6bHeight prior) x.1) x.2
    change (g6bCatalog m rowName prior ++ (g4dRows 0 p.ds).map f).Nodup
    apply nodup_append_disjoint
    · exact g6b_catalog_nodup m rowName prior hprior
    · apply g6b_map_nodup f _ (g6b_rows_nodup p.ds 0 hnd)
      intro x hx y hy he
      have hx' := g6b_rows_member p.ds 0 x hx
      have hy' := g6b_rows_member p.ds 0 y hy
      have hrx : x.1<p.ds.length := by simpa only [Nat.zero_add] using hx'.2.1
      have hry : y.1<p.ds.length := by simpa only [Nat.zero_add] using hy'.2.1
      have hax := haddr x.1 x.2 hrx (by simpa only [Nat.sub_zero] using hx'.2.2)
      have hay := haddr y.1 y.2 hry (by simpa only [Nat.sub_zero] using hy'.2.2)
      obtain ⟨hr,ha⟩ := g6b_even_name_inj _ _ _ _ hax hay he
      exact Prod.ext (hinj x.1 y.1 hrx hry hr) ha
    · intro q hq h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      have hx' := (g6b_rows_member p.ds 0 x hx).2.1
      have hr : x.1<p.ds.length := by simpa only [Nat.zero_add] using hx'
      have hl : q.length=2*(rowName (g6bHeight prior) x.1).length := by
        rw [← he]; exact g6b_even_name_length _ _
      exact hdis q hq x.1 hr hl

/-- A literal string predicate for the odd half-slice, using the real
base naming bijection rather than a second matrix or cube. -/
def g6bStringEmpty (m : Nat) (A : G6BWord → Bool) : Prop :=
  ∃ r, r<2^m ∧ ∀ a, a<2^m → A (g6bBaseName m (r,a)) = false

theorem g6b_string_empty_iff (m : Nat) (rowName : Nat → Nat → G6BWord) (tower : G4DDenseTower)
    (fixedBits : G6BWord → Bool) (l : G4BLower) (b : List Bool) (hn : g6bCatalogOK m rowName tower) :
    g6bStringEmpty m (g6bOracle (g6bCatalog m rowName tower) fixedBits (l.val b)) ↔
      g6EmptyExists (2^m) (2^m) l b := by
  let cat := g6bCatalog m rowName tower
  have hnd := g6b_catalog_nodup m rowName tower hn
  have hread : ∀ i, i<2^m*2^m → g6bOracle cat fixedBits (l.val b) (g6bBaseName m (g4dBaseDecode (2^m) (2^m) i)) = l.val b i := by
    intro i hi
    exact g6b_oracle_at cat fixedBits (l.val b) hnd i _ (g6b_base_catalog_at m rowName tower i hi)
  constructor
  · rintro ⟨r,hr,hrow⟩
    refine ⟨r,hr,?_⟩
    intro i hi he
    have hb := g6b_base_decode_bounds (2^m) (2^m) i hi
    have h := hrow (g4dBaseDecode (2^m) (2^m) i).2 hb.2
    have hp : (r,(g4dBaseDecode (2^m) (2^m) i).2) = g4dBaseDecode (2^m) (2^m) i := Prod.ext he.symm rfl
    rw [hp,hread i hi] at h
    exact h
  · rintro ⟨r,hr,hrow⟩
    refine ⟨r,hr,?_⟩
    intro a ha
    obtain ⟨i,hi,he⟩ := g4d_base_address (2^m) (2^m) r a hr ha
    have h := hread i hi
    rw [he] at h
    exact h.trans (hrow i hi (congrArg Prod.fst he))

/-- Lower kernel construction from actual clocked configurations. All
variable string names lie in the earlier catalog; other answers are fixed.
This proves the width and scope obligations, not the layer numeric budget. -/
def g6bKernelFamily {σ : Type} (step : σ → G6BAction σ) (catalog : List G6BWord)
    (fixedBits : G6BWord → Bool) (clock : Nat → Nat) (start : Nat → σ) : Nat → G3BDNF :=
  fun r => g6bKernelDNF step (g6bRoute catalog fixedBits) (clock r) (start r)

theorem g6b_kernel_family_contract {σ : Type} (step : σ → G6BAction σ) (catalog : List G6BWord)
    (fixedBits : G6BWord → Bool) (clock : Nat → Nat) (start : Nat → σ) (R T : Nat)
    (hclock : ∀ r, r<R → clock r≤T) :
    ∀ r, r<R → g3bWidth (g6bKernelFamily step catalog fixedBits clock start r) T ∧
      (∀ term, term ∈ g6bKernelFamily step catalog fixedBits clock start r → ∀ lit, lit ∈ term → lit.1<catalog.length) ∧
      (∀ v, g3bEval v (g6bKernelFamily step catalog fixedBits clock start r) = true ↔
        0 < g6bCount step (g6bOracle catalog fixedBits v) (clock r) (start r)) := by
  intro r hr
  have h := g6b_kernel_shape step (g6bRoute catalog fixedBits) catalog.length (clock r) (start r) (g6b_route_ok catalog fixedBits)
  refine ⟨fun term hm => Nat.le_trans (h.1 term hm) (hclock r hr),h.2,?_⟩
  intro v
  exact g6b_kernel_eval step (g6bRoute catalog fixedBits) v (clock r) (start r)

/-- If a finite operational query uses only the frozen window, its modular
verdict is unchanged by every later extension of that window. -/
theorem g6b_freeze_mod {σ : Type} (step : σ → G6BAction σ) (A C : G6BWord → Bool) (W t p : Nat) (c : σ)
    (hwin : g6bWindowOK step W t c) (he : ∀ q, q.length ≤ W → A q=C q) :
    (g6bCount step A t c % (p : Int) ≠ 0) ↔ (g6bCount step C t c % (p : Int) ≠ 0) := by
  rw [g6b_freeze_count step A C W he t c hwin]

/-- Every enumerated pair has an actual positional lookup. -/
theorem g6b_at_of_mem {α : Type} : ∀ (xs : List α) x, x ∈ xs → ∃ i, g6bAt i xs = some x
  | [],_,h => False.elim (List.not_mem_nil h)
  | y::ys,x,h => by
    rcases List.mem_cons.mp h with he | ht
    · subst x; exact ⟨0,rfl⟩
    · obtain ⟨i,hi⟩ := g6b_at_of_mem ys x ht
      exact ⟨i+1,hi⟩

/-- Exact string semantics of an actual newly added layer. -/
theorem g6b_upper_bit_semantics (m : Nat) (rowName : Nat → Nat → G6BWord) (prior : G4DDenseTower)
    (p : G4DDenseLayer) (fixedBits : G6BWord → Bool) (old : G4BLower) (g : List Nat) (mask b : List Bool)
    (hn : g6bCatalogOK m rowName (.push prior p)) (r a : Nat) (hr : r<p.ds.length) (ha : a ∈ markerDomain p.ds r) :
    g6bOracle (g6bCatalog m rowName (.push prior p)) fixedBits
      ((g4cStep (g4dStage (g4dLayerInput (2^m*2^m) prior p)).addr
        (g4dStage (g4dLayerInput (2^m*2^m) prior p)).K old g mask).val b)
      (g6bEvenName (rowName (g6bHeight prior) r) a) =
    tc2Actual g (g3bActive old.val p.K (g4Embed (g4bProject old.survivors mask) b)) (r,a) := by
  let off := g4dRealSize (2^m*2^m) prior
  let st := g4dStage (g4dLayerInput (2^m*2^m) prior p)
  have hm : (r,a) ∈ g4dRows 0 p.ds := by
    simpa only [Nat.zero_add] using g4d_rows_cover p.ds 0 r a hr ha
  obtain ⟨i,hi⟩ := g6b_at_of_mem _ (r,a) hm
  have hc := g6b_upper_catalog_at m rowName prior p i (r,a) hi
  have hv := g6b_oracle_at (g6bCatalog m rowName (.push prior p)) fixedBits
    ((g4cStep st.addr st.K old g mask).val b) (g6b_catalog_nodup m rowName (.push prior p) hn) (off+i) _ hc
  change g6bOracle _ _ _ _ = _
  rw [hv]
  have he : g4dFind (p.ds.length,0) (off+i) (g4dDenseEntries off p.ds) = (r,a) :=
    g6b_find_read (p.ds.length,0) (g4dRows 0 p.ds) off i (r,a) hi
  have hx : off+i ∉ digitAlphabet off := by
    intro h
    have hh := (digitAlphabet_mem off (off+i)).mp h
    exact (Nat.not_lt.mpr (Nat.le_add_right off i)) hh
  have haddr : st.addr (off+i) = some (r,a) := by
    change g4dAddr p.ds.length (digitAlphabet off) (g4dDenseEntries off p.ds) (off+i) = some (r,a)
    letI : Decidable ((off+i) ∈ digitAlphabet off) := g4dDecidableMem (off+i) (digitAlphabet off)
    rw [g4dAddr, ite_eq_right hx, he]
  change (g4cStep st.addr st.K old g mask).val b (off+i) = _
  simp only [g4cStep,haddr,tc2Actual,g3bActive]
  change (g3bEval (old.val (g4Embed (g4bProject old.survivors mask) b)) (g4dKernel p.ds.length p.K r) && markerTest r a g) = _
  simp only [g4dKernel,ite_eq_left hr]

/-- Each real coded row has the singleton law in physical string names.
Only address suffixes in the specified domain are asserted here. For GI1
that domain is the full range [0,2^r), as documented in the audit. -/
theorem g6b_upper_singleton (m : Nat) (rowName : Nat → Nat → G6BWord) (prior : G4DDenseTower)
    (p : G4DDenseLayer) (fixedBits : G6BWord → Bool) (old : G4BLower) (g : List Nat) (mask b : List Bool)
    (hn : g6bCatalogOK m rowName (.push prior p)) (hg : markerFit p.ds g) (r : Nat) (hr : r<p.ds.length) :
    ∃ a, a ∈ markerDomain p.ds r ∧ ∀ v, v ∈ markerDomain p.ds r →
      (g6bOracle (g6bCatalog m rowName (.push prior p)) fixedBits
        ((g4cStep (g4dStage (g4dLayerInput (2^m*2^m) prior p)).addr
          (g4dStage (g4dLayerInput (2^m*2^m) prior p)).K old g mask).val b)
        (g6bEvenName (rowName (g6bHeight prior) r) v) = true ↔
        g3bEval (old.val (g4Embed (g4bProject old.survivors mask) b)) (p.K r) = true ∧ v=a) := by
  obtain ⟨a,ha,hlook⟩ := g4d_fit_lookup p.ds g r hg hr
  refine ⟨a,ha,?_⟩
  intro v hv
  rw [g6b_upper_bit_semantics m rowName prior p fixedBits old g mask b hn r v hr hv,tc2_actual_spec]
  change (g3bEval (old.val (g4Embed (g4bProject old.survivors mask) b)) (p.K r) = true ∧ markerTest r v g = true) ↔ _
  rw [tc2_lookup_test v g r,hlook]
  constructor
  · rintro ⟨hk,he⟩
    exact ⟨hk,(Option.some.inj he).symm⟩
  · rintro ⟨hk,he⟩
    subst v; exact ⟨hk,rfl⟩

/-- End-to-end finite string witness at every modulus with a residue
certificate. All prior quantitative conditions are preserved. -/
theorem g6b_dense_string_error {σ : Type} (a q L N time p m : Nat) (tower : G4DDenseTower)
    (step : σ → G6BAction σ) (c : σ) (rowName : Nat → Nat → G6BWord) (fixedBits : G6BWord → Bool)
    (hN : N=2^m) (hLsize : L=2^m)
    (hp : g4dDenseOK (N*L) tower) (ha : a ≤ q) (hq : q ≤ fixedP a q L)
    (hmarg : q*L ≤ 2*fixedQ a q L) (hqpos : 0 < q) (hL : 0 < L) (hB : 0 < fixedQ a q L)
    (hc : 8*a*(g4cBottom (g4eDensePlan N L tower)).w < q)
    (hbudget : (g4cBottom (g4eDensePlan N L tower)).den*
      ((g4cBottom (g4eDensePlan N L tower)).H*((fixedP a q L)^N*
      (8*a*(g4cBottom (g4eDensePlan N L tower)).w)^((g4cBottom (g4eDensePlan N L tower)).d+1))) ≤
      (g4cBottom (g4eDensePlan N L tower)).num*
      (q^(g4cBottom (g4eDensePlan N L tower)).d*(fixedQ a q L)^N*
      (q-8*a*(g4cBottom (g4eDensePlan N L tower)).w)))
    (hden : 0 < (g4dTopParams tower).den) (hquarter : 4*(g4dTopParams tower).num ≤ (g4dTopParams tower).den)
    (hmean : 16*g4eTotal a q L (g4eDensePlan N L tower) < N*g4eKeep a q L (g4eDensePlan N L tower))
    (hgap : 2*(g4eTotal a q L (g4eDensePlan N L tower)*((p-1)*(time*(g4dTopParams tower).d))) <
      N*g4eKeep a q L (g4eDensePlan N L tower))
    (hH : g4dRealSize (N*L) tower ≤ (g4dTopParams tower).H) (hw : 1 ≤ (g4dTopParams tower).w)
    (hcheck : g6bFermatCheck p = true) (hcat : g6bCatalogOK m rowName tower) :
    ∃ l, l ∈ g4dDenseLaw a q L N tower ∧
      g4eSupported a q L N (g4dBaseDecode N L) (g4eDensePlan N L tower) l ∧
      (p-1)*(time*(g4dTopParams tower).d) < g4FreeCount l.survivors ∧
      ∃ b, b.length = g4FreeCount l.survivors ∧
        ¬ ((g6bCount step (g6bOracle (g6bCatalog m rowName tower) fixedBits (l.val b)) time c % (p : Int) ≠ 0) ↔
          g6bStringEmpty m (g6bOracle (g6bCatalog m rowName tower) fixedBits (l.val b))) := by
  subst N; subst L
  let cat := g6bCatalog m rowName tower
  let route := g6bRoute cat fixedBits
  let M := g6bUnroll step route time c
  have hscope : g6MachineScope (g4dRealSize (2^m*2^m) tower) M := by
    have hh := g6b_unroll_scope step route cat.length (g6b_route_ok cat fixedBits) time c
    change g6MachineScope (g6bCatalog m rowName tower).length M at hh
    rw [g6b_catalog_length] at hh
    exact hh
  obtain ⟨l,hl,hpos,hR,b,hb,hm⟩ := g6_dense_finite_mod_error a q (2^m) (2^m) time p tower M hp ha hq hmarg hqpos hL hB hc hbudget
    hden hquarter hmean hgap hH hw (g6b_fermat_check_ge p hcheck) (g6b_fermat_check_sound p hcheck) hscope
    (g6b_unroll_depth step route time c)
  refine ⟨l,hl,hpos,hR,b,hb,?_⟩
  have he : g6MachineCount (l.val b) M = g6bCount step (g6bOracle cat fixedBits (l.val b)) time c :=
    g6b_unroll_count step route (l.val b) time c
  intro h
  apply hm
  rw [he]
  exact h.trans (g6b_string_empty_iff m rowName tower fixedBits l b hcat)

/-- Later layers preserve the values of every earlier variable string,
with the same residual-coordinate embedding as the dense tower. -/
theorem g6b_old_string_preserved (m : Nat) (rowName : Nat → Nat → G6BWord) (prior : G4DDenseTower)
    (p : G4DDenseLayer) (fixedBits : G6BWord → Bool) (old : G4BLower) (g : List Nat) (mask b : List Bool)
    (hn : g6bCatalogOK m rowName (.push prior p)) (q : G6BWord)
    (hq : q ∈ g6bCatalog m rowName prior) :
    g6bOracle (g6bCatalog m rowName (.push prior p)) fixedBits
      ((g4cStep (g4dStage (g4dLayerInput (2^m*2^m) prior p)).addr
        (g4dStage (g4dLayerInput (2^m*2^m) prior p)).K old g mask).val b) q =
    g6bOracle (g6bCatalog m rowName prior) fixedBits
      (old.val (g4Embed (g4bProject old.survivors mask) b)) q := by
  let cat := g6bCatalog m rowName prior
  let st := g4dStage (g4dLayerInput (2^m*2^m) prior p)
  obtain ⟨i,hi⟩ := g6b_at_of_mem cat q hq
  have hpos := g6b_at_bound i cat q hi
  rw [show cat.length = g4dRealSize (2^m*2^m) prior from g6b_catalog_length m rowName prior] at hpos
  have ha : g6bAt i (g6bCatalog m rowName (.push prior p)) = some q := g6b_at_append i cat _ q hi
  have hn' : g6bCatalogOK m rowName prior := hn.1
  have h1 := g6b_oracle_at _ fixedBits ((g4cStep st.addr st.K old g mask).val b)
    (g6b_catalog_nodup m rowName (.push prior p) hn) i q ha
  have h2 := g6b_oracle_at cat fixedBits (old.val (g4Embed (g4bProject old.survivors mask) b))
    (g6b_catalog_nodup m rowName prior hn') i q hi
  rw [h1,h2]
  exact g4d_dense_lower_value (g4dTopParams prior) p.upper p.ds (g4dRealSize (2^m*2^m) prior)
    p.K p.k p.rounds p.L p.T old g mask b i hpos

/-- The row predicate, too, depends only on the finite frozen window. -/
theorem g6b_freeze_target (m W : Nat) (A C : G6BWord → Bool) (hw : 2*m+1≤W)
    (he : ∀ q, q.length≤W → A q=C q) : g6bStringEmpty m A ↔ g6bStringEmpty m C := by
  constructor
  · rintro ⟨r,hr,hrow⟩
    refine ⟨r,hr,?_⟩
    intro a ha
    rw [← he (g6bBaseName m (r,a)) (by rw [g6b_base_name_length]; exact hw)]
    exact hrow a ha
  · rintro ⟨r,hr,hrow⟩
    refine ⟨r,hr,?_⟩
    intro a ha
    rw [he (g6bBaseName m (r,a)) (by rw [g6b_base_name_length]; exact hw)]
    exact hrow a ha

/-- The disagreement cannot be changed by answers outside the window. -/
theorem g6b_freeze_error {σ : Type} (step : σ → G6BAction σ) (A C : G6BWord → Bool) (W t p m : Nat) (c : σ)
    (hwin : g6bWindowOK step W t c) (hw : 2*m+1≤W) (he : ∀ q, q.length≤W → A q=C q)
    (herr : ¬ ((g6bCount step A t c % (p : Int) ≠ 0) ↔ g6bStringEmpty m A)) :
      ¬ ((g6bCount step C t c % (p : Int) ≠ 0) ↔ g6bStringEmpty m C) := by
  intro h
  apply herr
  exact (g6b_freeze_mod step A C W t p c hwin he).trans (h.trans (g6b_freeze_target m W A C hw he).symm)

#print axioms g6b_pow_residue
#print axioms g6b_fermat_check_ge
#print axioms g6b_fermat_check_sound
#print axioms g6b_fermat_two
#print axioms g6b_fermat_three
#print axioms g6b_fermat_five
#print axioms g6b_fermat_seven
#print axioms g6b_fermat_eleven
#print axioms g6b_fermat_reject_four
#print axioms g6b_at_bound
#print axioms g6b_at_exists
#print axioms g6b_at_mem
#print axioms g6b_index_sound
#print axioms g6b_index_at
#print axioms g6b_at_map
#print axioms g6b_at_append
#print axioms g6b_at_append_right
#print axioms g6b_route_ok
#print axioms g6b_oracle_at
#print axioms g6b_oracle_fixed
#print axioms g6b_bits_length
#print axioms g6b_bits_roundtrip
#print axioms g6b_bits_injective
#print axioms g6b_base_name_length
#print axioms g6b_even_name_length
#print axioms g6b_catalog_length
#print axioms g6b_find_read
#print axioms g6b_base_catalog_at
#print axioms g6b_upper_catalog_at
#print axioms g6b_unroll_count
#print axioms g6b_unroll_depth
#print axioms g6b_unroll_scope
#print axioms g6b_freeze_count
#print axioms g6b_sum_nonneg
#print axioms g6b_any_positive
#print axioms g6b_kernel_eval
#print axioms g6b_kernel_shape
#print axioms g6b_checked_mod_witness
#print axioms g6b_rows_member
#print axioms g6b_map_nodup
#print axioms g6b_rows_nodup
#print axioms g6b_split_append
#print axioms g6b_base_name_inj
#print axioms g6b_even_name_inj
#print axioms g6b_uniform_row_bounds
#print axioms g6b_base_decode_bounds
#print axioms g6b_catalog_nodup
#print axioms g6b_string_empty_iff
#print axioms g6b_kernel_family_contract
#print axioms g6b_freeze_mod
#print axioms g6b_at_of_mem
#print axioms g6b_upper_bit_semantics
#print axioms g6b_upper_singleton
#print axioms g6b_dense_string_error

#print axioms g6b_old_string_preserved
#print axioms g6b_freeze_target
#print axioms g6b_freeze_error

end GlobalSingletonEncoding


/-! G6b2: actual computation-code parser and complete finite GI1 catalog.
The supplied numbering of machines is represented by initial(i,u). The
clock discipline is a local property of the transition system, not a
premise about already selected oracle answers. All length intervals are
half-open. The finite schedule starts at n=2m+1 and covers row lengths
[n,cut h); a layer of row lengths [cut j,cut(j+1)) has output lengths
[2*cut j,2*cut(j+1)). All arithmetic/numeric feasibility remains explicit.
-/
namespace GlobalSingletonEncoding

structure G6CCode where
  machine : Nat
  input : G6BWord
  ticks : Nat

def g6cRepeat (b : Bool) : Nat → G6BWord
  | 0 => []
  | n+1 => b :: g6cRepeat b n

def g6cEncode (c : G6CCode) : G6BWord :=
  g6cRepeat false c.machine ++ true ::
    (g6cRepeat false c.input.length ++ true :: (c.input ++ g6cRepeat true c.ticks))

def g6cUnary : G6BWord → Option (Nat × G6BWord)
  | [] => none
  | true::xs => some (0,xs)
  | false::xs => (g6cUnary xs).map (fun p => (p.1+1,p.2))

def g6cTake : Nat → G6BWord → Option (G6BWord × G6BWord)
  | 0,xs => some ([],xs)
  | _+1,[] => none
  | n+1,b::bs => (g6cTake n bs).map (fun p => (b::p.1,p.2))

def g6cReadOnes : G6BWord → Option Nat
  | [] => some 0
  | false::_ => none
  | true::xs => (g6cReadOnes xs).map Nat.succ

def g6cRawDecode (w : G6BWord) : Option G6CCode :=
  match g6cUnary w with
  | none => none
  | some (i,rest) => match g6cUnary rest with
    | none => none
    | some (n,payload) => match g6cTake n payload with
      | none => none
      | some (u,tail) => (g6cReadOnes tail).map (fun t => ⟨i,u,t⟩)

/-- Exact validation, including rejection of malformed codes. -/
def g6cDecode (w : G6BWord) : Option G6CCode :=
  match g6cRawDecode w with
  | none => none
  | some c => if g6cEncode c = w then some c else none

theorem g6c_repeat_length (b : Bool) : ∀ n, (g6cRepeat b n).length = n
  | 0 => rfl
  | n+1 => by simp only [g6cRepeat,List.length_cons,g6c_repeat_length b n]

theorem g6c_encode_length (c : G6CCode) :
    (g6cEncode c).length = c.machine+2*c.input.length+c.ticks+2 := by
  simp only [g6cEncode,List.length_append,List.length_cons,g6c_repeat_length]
  omega

theorem g6c_unary_roundtrip : ∀ n rest, g6cUnary (g6cRepeat false n ++ true::rest) = some (n,rest)
  | 0,_ => rfl
  | n+1,rest => by simp only [g6cRepeat,List.cons_append,g6cUnary,g6c_unary_roundtrip n rest,Option.map]

theorem g6c_take_roundtrip : ∀ u rest, g6cTake u.length (u++rest) = some (u,rest)
  | [],_ => rfl
  | b::bs,rest => by
    simp only [List.length_cons,List.cons_append,g6cTake,g6c_take_roundtrip bs rest,Option.map]

theorem g6c_ones_roundtrip : ∀ t, g6cReadOnes (g6cRepeat true t) = some t
  | 0 => rfl
  | t+1 => by simp only [g6cRepeat,g6cReadOnes,g6c_ones_roundtrip t,Option.map]

theorem g6c_decode_roundtrip (c : G6CCode) : g6cDecode (g6cEncode c) = some c := by
  cases c with
  | mk i u t =>
    have h : g6cRawDecode (g6cEncode ⟨i,u,t⟩) = some ⟨i,u,t⟩ := by
      simp only [g6cEncode,g6cRawDecode,g6c_unary_roundtrip,g6c_take_roundtrip,g6c_ones_roundtrip,Option.map]
    simp only [g6cDecode,h,ite_true]

theorem g6c_decode_sound (w : G6BWord) (c : G6CCode) (h : g6cDecode w = some c) : g6cEncode c = w := by
  cases hd : g6cRawDecode w with
  | none => simp only [g6cDecode,hd] at h; cases h
  | some d =>
    by_cases he : g6cEncode d = w
    · have hh : some d = some c := by simpa only [g6cDecode,hd,ite_eq_left he] using h
      have hdc := Option.some.inj hh
      subst c; exact he
    · simp only [g6cDecode,hd,ite_eq_right he] at h; cases h

theorem g6c_decode_clock (w : G6BWord) (c : G6CCode) (h : g6cDecode w = some c) : c.ticks < w.length := by
  rw [← g6c_decode_sound w c h,g6c_encode_length]; omega

structure G6CProgram (σ : Type) where
  step : σ → G6BAction σ
  initial : Nat → G6BWord → σ
  tape : σ → Nat

/-- Writing a query symbol costs an action. Both answer/choice branches
must obey this local discipline, even if one branch is unreachable. -/
def g6cDiscipline {σ : Type} (P : G6CProgram σ) : Prop :=
  (∀ i u, P.tape (P.initial i u)=0) ∧ ∀ c,
    match P.step c with
    | .halt _ => True
    | .step d => P.tape d ≤ P.tape c+1
    | .fork l r => P.tape l ≤ P.tape c+1 ∧ P.tape r ≤ P.tape c+1
    | .ask q l r => q.length ≤ P.tape c ∧ P.tape l ≤ P.tape c+1 ∧ P.tape r ≤ P.tape c+1

theorem g6c_window {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (W : Nat) : ∀ t c,
    P.tape c+t ≤ W → g6bWindowOK P.step W t c
  | 0,_,_ => True.intro
  | t+1,c,h => by
    have ht := hd.2 c
    cases he : P.step c with
    | halt b => simp only [g6bWindowOK,he]
    | step d =>
      rw [he] at ht
      simp only [g6bWindowOK,he]
      exact g6c_window P hd W t d (by omega)
    | fork l r =>
      rw [he] at ht
      simp only [g6bWindowOK,he]
      exact ⟨g6c_window P hd W t l (by have hh:=ht.1; omega),g6c_window P hd W t r (by have hh:=ht.2; omega)⟩
    | ask q l r =>
      rw [he] at ht
      simp only [g6bWindowOK,he]
      exact ⟨by have hh:=ht.1; omega,g6c_window P hd W t l (by have hh:=ht.2.1; omega),
        g6c_window P hd W t r (by have hh:=ht.2.2; omega)⟩

theorem g6c_code_window {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (row : G6BWord) (c : G6CCode) (hc : g6cDecode row = some c) :
    g6bWindowOK P.step (row.length-1) c.ticks (P.initial c.machine c.input) := by
  apply g6c_window P hd
  rw [hd.1]; have h:=g6c_decode_clock row c hc; omega

def g6cCountCode {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (row : G6BWord) : Int :=
  match g6cDecode row with
  | none => 0
  | some c => g6bCount P.step A c.ticks (P.initial c.machine c.input)

def g6cKernel {σ : Type} (P : G6CProgram σ) (catalog : List G6BWord)
    (fixedBits : G6BWord → Bool) (row : G6BWord) : G3BDNF :=
  match g6cDecode row with
  | none => []
  | some c => g6bKernelDNF P.step (g6bRoute catalog fixedBits) c.ticks (P.initial c.machine c.input)

theorem g6c_kernel_eval {σ : Type} (P : G6CProgram σ) (catalog : List G6BWord)
    (fixedBits : G6BWord → Bool) (row : G6BWord) (v : Nat → Bool) :
    g3bEval v (g6cKernel P catalog fixedBits row) = true ↔
      0 < g6cCountCode P (g6bOracle catalog fixedBits v) row := by
  cases h : g6cDecode row with
  | none => simp [g6cKernel,g6cCountCode,h,g3bEval]
  | some c =>
    simp only [g6cKernel,g6cCountCode,h]
    exact g6b_kernel_eval P.step (g6bRoute catalog fixedBits) v c.ticks (P.initial c.machine c.input)

theorem g6c_kernel_shape {σ : Type} (P : G6CProgram σ) (catalog : List G6BWord)
    (fixedBits : G6BWord → Bool) (row : G6BWord) (T : Nat) (hr : row.length ≤ T) :
    g3bWidth (g6cKernel P catalog fixedBits row) T ∧
      ∀ term, term ∈ g6cKernel P catalog fixedBits row → ∀ lit, lit ∈ term → lit.1 < catalog.length := by
  cases h : g6cDecode row with
  | none =>
    simp only [g6cKernel,h]
    exact ⟨fun _ hm => False.elim (List.not_mem_nil hm),fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | some c =>
    have hs := g6b_kernel_shape P.step (g6bRoute catalog fixedBits) catalog.length c.ticks
      (P.initial c.machine c.input) (g6b_route_ok catalog fixedBits)
    simp only [g6cKernel,h]
    exact ⟨fun term hm => Nat.le_trans (hs.1 term hm) (by have ht:=g6c_decode_clock row c h; omega),hs.2⟩

theorem g6c_code_congr {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (A C : G6BWord → Bool) (row : G6BWord)
    (he : ∀ q, q.length < row.length → A q=C q) : g6cCountCode P A row = g6cCountCode P C row := by
  cases h : g6cDecode row with
  | none => simp only [g6cCountCode,h]
  | some c =>
    have hpos : 0 < row.length := by have hh:=g6c_decode_clock row c h; omega
    simp only [g6cCountCode,h]
    exact g6b_freeze_count P.step A C (row.length-1) (fun q hq => he q (by omega))
      c.ticks (P.initial c.machine c.input) (g6c_code_window P hd row c h)

/-! Complete interval catalog. Suffix index is the little-endian value
of the actual physical suffix, not a chosen subset of addresses. -/
theorem g6c_value_bound : ∀ w : G6BWord, g6bValue w < 2^w.length
  | [] => by decide
  | b::bs => by
    have h := g6c_value_bound bs
    simp only [List.length_cons,Nat.pow_succ,g6bValue]
    cases b <;> simp only [Bool.false_eq_true,reduceIte] <;> omega

theorem g6c_bits_complete : ∀ w : G6BWord, g6bBits w.length (g6bValue w) = w
  | [] => rfl
  | b::bs => by
    have h := g6c_bits_complete bs
    cases b with
    | false =>
      have h1 : (0+2*g6bValue bs)%2 ≠ 1 := by omega
      have h2 : (0+2*g6bValue bs)/2 = g6bValue bs := by omega
      have h3 : decide ((0+2*g6bValue bs)%2=1) = false := by
        cases he : decide ((0+2*g6bValue bs)%2=1) with
        | false => rfl
        | true => exact False.elim (h1 (of_decide_eq_true he))
      simp only [List.length_cons,g6bValue,Bool.false_eq_true,reduceIte,g6bBits,h3,h2,h]
    | true =>
      have h1 : (1+2*g6bValue bs)%2=1 := by omega
      have h2 : (1+2*g6bValue bs)/2 = g6bValue bs := by omega
      simp only [List.length_cons,g6bValue,reduceIte,g6bBits,decide_eq_true h1,h2,h]

def g6cRows (lo : Nat) : Nat → List G6BWord
  | 0 => []
  | k+1 => g6cRows lo k ++ finiteWords [false,true] (lo+k)

theorem g6c_rows_spec (lo : Nat) : ∀ k w, w ∈ g6cRows lo k ↔ lo ≤ w.length ∧ w.length < lo+k
  | 0, w => by
    constructor
    · intro h; cases h
    · intro h; have hh:=h.1; have hh':=h.2; omega
  | k+1,w => by
    rw [g6cRows,List.mem_append,g6c_rows_spec lo k,finiteWords_mem]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,by have hh:=h.2; omega⟩
      · exact ⟨by have hh:=h.1; omega,by have hh:=h.1; omega⟩
    · intro h
      by_cases hh : w.length < lo+k
      · exact Or.inl ⟨h.1,hh⟩
      · apply Or.inr
        refine ⟨by have h1:=h.2; omega,?_⟩
        intro b _; cases b <;> simp

theorem g6c_rows_nodup (lo : Nat) : ∀ k, (g6cRows lo k).Nodup
  | 0 => List.nodup_nil
  | k+1 => by
    apply nodup_append_disjoint _ _ (g6c_rows_nodup lo k) (finiteWords_nodup [false,true] (by decide) _)
    intro w hw hx
    have hl := ((g6c_rows_spec lo k w).mp hw).2
    have he := ((finiteWords_mem [false,true] (lo+k) w).mp hx).1
    omega

def g6cDomains (rows : List G6BWord) : MarkerDomains := rows.map (fun w => digitAlphabet (2^w.length))

theorem g6c_domains_nd : ∀ rows, markerND (g6cDomains rows)
  | [] => True.intro
  | _::ws => ⟨digitAlphabet_nodup _,g6c_domains_nd ws⟩

theorem g6c_domain_at : ∀ rows r w, g6bAt r rows = some w →
    markerDomain (g6cDomains rows) r = digitAlphabet (2^w.length)
  | [],r,_,h => by cases r <;> cases h
  | x::xs,0,w,h => by
    have he : x=w := Option.some.inj h
    subst w; rfl
  | _::xs,r+1,w,h => g6c_domain_at xs r w h

structure G6CStageParams where
  count : Nat
  upper : G4CParams
  k : Nat
  rounds : Nat
  L : Nat
  T : Nat

def g6cCut (m : Nat) (plan : Nat → G6CStageParams) : Nat → Nat
  | 0 => 2*m+1
  | j+1 => g6cCut m plan j+(plan j).count

def g6cStageRows (m : Nat) (plan : Nat → G6CStageParams) (j : Nat) : List G6BWord :=
  g6cRows (g6cCut m plan j) (plan j).count

def g6cRowName (m : Nat) (plan : Nat → G6CStageParams) (j r : Nat) : G6BWord :=
  (g6bAt r (g6cStageRows m plan j)).getD []

def g6cLayer {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (plan : Nat → G6CStageParams) (j : Nat) (prior : G4DDenseTower) : G4DDenseLayer :=
  ⟨(plan j).upper,g6cDomains (g6cStageRows m plan j),
    fun r => g6cKernel P (g6bCatalog m (g6cRowName m plan) prior) fixedBits (g6cRowName m plan j r),
    (plan j).k,(plan j).rounds,(plan j).L,(plan j).T⟩

def g6cBuild {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) : Nat → G4DDenseTower
  | 0 => .base base
  | j+1 => let prior := g6cBuild P fixedBits m base plan j
    .push prior (g6cLayer P fixedBits m plan j prior)

theorem g6c_height {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) : ∀ h,
    g6bHeight (g6cBuild P fixedBits m base plan h) = h
  | 0 => rfl
  | j+1 => by simp only [g6cBuild,g6bHeight,g6c_height P fixedBits m base plan j]

theorem g6c_cut_base (m : Nat) (plan : Nat → G6CStageParams) : ∀ j, 2*m+1 ≤ g6cCut m plan j
  | 0 => Nat.le_refl _
  | j+1 => Nat.le_trans (g6c_cut_base m plan j) (by simp only [g6cCut]; omega)

theorem g6c_name_at (m : Nat) (plan : Nat → G6CStageParams) (j r : Nat)
    (hr : r<(g6cStageRows m plan j).length) :
    g6bAt r (g6cStageRows m plan j) = some (g6cRowName m plan j r) := by
  obtain ⟨w,hw⟩ := g6b_at_exists r (g6cStageRows m plan j) hr
  simp only [g6cRowName,hw,Option.getD]

theorem g6c_name_range (m : Nat) (plan : Nat → G6CStageParams) (j r : Nat)
    (hr : r<(g6cStageRows m plan j).length) :
    g6cCut m plan j ≤ (g6cRowName m plan j r).length ∧
      (g6cRowName m plan j r).length < g6cCut m plan (j+1) :=
  (g6c_rows_spec _ _ _).mp (g6b_at_mem r _ _ (g6c_name_at m plan j r hr))

theorem g6c_name_inj (m : Nat) (plan : Nat → G6CStageParams) (j r i : Nat)
    (hr : r<(g6cStageRows m plan j).length) (hi : i<(g6cStageRows m plan j).length)
    (he : g6cRowName m plan j r=g6cRowName m plan j i) : r=i := by
  have hnd := g6c_rows_nodup (g6cCut m plan j) (plan j).count
  have h1 := g6b_index_at _ _ r hnd (g6c_name_at m plan j r hr)
  have h2 := g6b_index_at _ _ i hnd (g6c_name_at m plan j i hi)
  rw [he,h2] at h1
  exact (Option.some.inj h1).symm

theorem g6c_domain_range (m : Nat) (plan : Nat → G6CStageParams) (j r a : Nat)
    (hr : r<(g6cDomains (g6cStageRows m plan j)).length) :
    a ∈ markerDomain (g6cDomains (g6cStageRows m plan j)) r ↔ a<2^(g6cRowName m plan j r).length := by
  have hh : r<(g6cStageRows m plan j).length := by simpa only [g6cDomains,List.length_map] using hr
  rw [g6c_domain_at _ _ _ (g6c_name_at m plan j r hh),digitAlphabet_mem]

/-- One catalog slice: exactly all full suffixes of every row in the interval. -/
theorem g6c_stage_catalog (m : Nat) (plan : Nat → G6CStageParams) (j : Nat) (q : G6BWord) :
    q ∈ (g4dRows 0 (g6cDomains (g6cStageRows m plan j))).map
      (fun x => g6bEvenName (g6cRowName m plan j x.1) x.2) ↔
    ∃ row a, g6cCut m plan j ≤ row.length ∧ row.length<g6cCut m plan (j+1) ∧
      a<2^row.length ∧ q=g6bEvenName row a := by
  constructor
  · intro hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    obtain ⟨_,hr,ha⟩ := g6b_rows_member _ 0 x hx
    rw [Nat.zero_add] at hr
    rw [Nat.sub_zero] at ha
    have hh : x.1<(g6cStageRows m plan j).length := by simpa only [g6cDomains,List.length_map] using hr
    obtain ⟨hlo,hhi⟩ := g6c_name_range m plan j x.1 hh
    exact ⟨g6cRowName m plan j x.1,x.2,hlo,hhi,(g6c_domain_range m plan j x.1 x.2 hr).mp ha,he.symm⟩
  · rintro ⟨row,a,hlo,hhi,ha,he⟩
    have hm : row ∈ g6cStageRows m plan j := (g6c_rows_spec _ _ _).mpr ⟨hlo,hhi⟩
    obtain ⟨r,hr⟩ := g6b_at_of_mem _ row hm
    have hidx := g6b_at_bound r _ row hr
    have hname : g6cRowName m plan j r=row := by simp only [g6cRowName,hr,Option.getD]
    have hbound : r<(g6cDomains (g6cStageRows m plan j)).length := by simpa only [g6cDomains,List.length_map] using hidx
    have ha' : a ∈ markerDomain (g6cDomains (g6cStageRows m plan j)) r :=
      (g6c_domain_range m plan j r a hbound).mpr (by rw [hname]; exact ha)
    have hp := g4d_rows_cover (g6cDomains (g6cStageRows m plan j)) 0 r a hbound ha'
    apply List.mem_map.mpr
    refine ⟨(r,a),by simpa only [Nat.zero_add] using hp,?_⟩
    change g6bEvenName (g6cRowName m plan j r) a=q
    rw [hname,he]

/-- All catalog words are either base half-slice bits or one of the actual
coded rows of the specified lengths. No missing suffix or future row. -/
def g6cVar (m cut : Nat) (q : G6BWord) : Prop :=
  (∃ r a, r<2^m ∧ a<2^m ∧ q=g6bBaseName m (r,a)) ∨
  (∃ row a, 2*m+1≤row.length ∧ row.length<cut ∧ a<2^row.length ∧ q=g6bEvenName row a)

theorem g6c_uniform_domain (L : Nat) : ∀ n r, r<n →
    markerDomain (uniformMarkerDomains L n) r = digitAlphabet L
  | 0,r,h => by omega
  | n+1,0,_ => rfl
  | n+1,r+1,h => g6c_uniform_domain L n r (by omega)

theorem g6c_base_spec (m : Nat) (base : G4CParams) (rowName : Nat → Nat → G6BWord) (q : G6BWord) :
    q ∈ g6bCatalog m rowName (.base base) ↔ ∃ r a, r<2^m ∧ a<2^m ∧ q=g6bBaseName m (r,a) := by
  change q ∈ (g4dRows 0 (uniformMarkerDomains (2^m) (2^m))).map (g6bBaseName m) ↔ _
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    obtain ⟨hr,ha⟩ := g6b_uniform_row_bounds _ _ p hp
    exact ⟨p.1,p.2,hr,ha,he.symm⟩
  · rintro ⟨r,a,hr,ha,he⟩
    have hidx : r<(uniformMarkerDomains (2^m) (2^m)).length := by rw [uniform_marker_length]; exact hr
    have haddr : a ∈ markerDomain (uniformMarkerDomains (2^m) (2^m)) r := by
      rw [g6c_uniform_domain _ _ _ hr,digitAlphabet_mem]; exact ha
    have hp := g4d_rows_cover (uniformMarkerDomains (2^m) (2^m)) 0 r a hidx haddr
    exact List.mem_map.mpr ⟨(r,a),by simpa only [Nat.zero_add] using hp,he.symm⟩

theorem g6c_catalog_spec {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) : ∀ h q,
    q ∈ g6bCatalog m (g6cRowName m plan) (g6cBuild P fixedBits m base plan h) ↔ g6cVar m (g6cCut m plan h) q
  | 0,q => by
    rw [g6cBuild,g6c_base_spec,g6cVar,g6cCut]
    constructor
    · exact Or.inl
    · rintro (h|⟨row,a,hlo,hhi,_,_⟩)
      · exact h
      · exact False.elim (Nat.not_lt_of_ge hlo hhi)
  | j+1,q => by
    simp only [g6cBuild,g6bCatalog,g6c_height,g6cLayer,List.mem_append,g6c_catalog_spec P fixedBits m base plan j,g6c_stage_catalog]
    constructor
    · rintro (h|⟨row,a,hlo,hhi,ha,he⟩)
      · rcases h with hb | ⟨row,a,hlo,hhi,ha,he⟩
        · exact Or.inl hb
        · exact Or.inr ⟨row,a,hlo,by simp only [g6cCut]; omega,ha,he⟩
      · exact Or.inr ⟨row,a,Nat.le_trans (g6c_cut_base m plan j) hlo,hhi,ha,he⟩
    · rintro (hb|⟨row,a,hlo,hhi,ha,he⟩)
      · exact Or.inl (Or.inl hb)
      · rcases Nat.lt_or_ge row.length (g6cCut m plan j) with hh | hh
        · exact Or.inl (Or.inr ⟨row,a,hlo,hh,ha,he⟩)
        · exact Or.inr ⟨row,a,hh,hhi,ha,he⟩

theorem g6c_var_length (m cut : Nat) (q : G6BWord) (hc : 2*m+1≤cut) (hq : g6cVar m cut q) :
    q.length<2*cut := by
  rcases hq with ⟨r,a,_,_,he⟩ | ⟨row,a,_,hr,_,he⟩
  · rw [he,g6b_base_name_length]; omega
  · rw [he,g6b_even_name_length]; omega

theorem g6c_catalog_ok {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) : ∀ h,
    g6bCatalogOK m (g6cRowName m plan) (g6cBuild P fixedBits m base plan h)
  | 0 => True.intro
  | j+1 => by
    simp only [g6cBuild,g6bCatalogOK,g6c_height,g6cLayer]
    refine ⟨g6c_catalog_ok P fixedBits m base plan j,g6c_domains_nd _,?_,?_,?_⟩
    · intro r a hr ha
      exact (g6c_domain_range m plan j r a hr).mp ha
    · intro r i hr hi he
      apply g6c_name_inj m plan j r i
      · simpa only [g6cDomains,List.length_map] using hr
      · simpa only [g6cDomains,List.length_map] using hi
      · exact he
    · intro q hq r hr he
      have hv := (g6c_catalog_spec P fixedBits m base plan j q).mp hq
      have hshort := g6c_var_length m _ q (g6c_cut_base m plan j) hv
      have hh : r<(g6cStageRows m plan j).length := by simpa only [g6cDomains,List.length_map] using hr
      have hlo := (g6c_name_range m plan j r hh).1
      omega

/-! Exact routing across the boundary. Earlier variable names are covered,
all other short names genuinely use the background; none are future bits. -/
theorem g6c_index_none (q : G6BWord) : ∀ catalog, q ∉ catalog → g6bIndex q catalog = none
  | [],_ => rfl
  | x::xs,h => by
    have hn : q≠x := fun he => h (List.mem_cons.mpr (Or.inl he))
    have ht : q∉xs := fun hm => h (List.mem_cons_of_mem x hm)
    simp only [g6bIndex,ite_eq_right hn,g6c_index_none q xs ht,Option.map]

theorem g6c_short_not_future {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) (j : Nat) (q : G6BWord)
    (hq : q.length<2*g6cCut m plan j) :
    q ∈ g6bCatalog m (g6cRowName m plan) (g6cBuild P fixedBits m base plan (j+1)) ↔
      q ∈ g6bCatalog m (g6cRowName m plan) (g6cBuild P fixedBits m base plan j) := by
  rw [g6c_catalog_spec,g6c_catalog_spec]
  constructor
  · rintro (hb|⟨row,a,hlo,hhi,ha,he⟩)
    · exact Or.inl hb
    · have hh : q.length=2*row.length := by rw [he,g6b_even_name_length]
      exact Or.inr ⟨row,a,hlo,by omega,ha,he⟩
  · rintro (hb|⟨row,a,hlo,hhi,ha,he⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨row,a,hlo,by simp only [g6cCut]; omega,ha,he⟩

/-- The clock bound is derived from the actual code and the local tape rule.
The band condition is exactly the dyadic acyclicity condition. -/
theorem g6c_stage_window {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (m : Nat) (plan : Nat → G6CStageParams) (j r : Nat)
    (hband : (plan j).count≤g6cCut m plan j) (hr : r<(g6cStageRows m plan j).length)
    (c : G6CCode) (hc : g6cDecode (g6cRowName m plan j r)=some c) :
    g6bWindowOK P.step (2*g6cCut m plan j-1) c.ticks (P.initial c.machine c.input) := by
  have hh := (g6c_name_range m plan j r hr).2
  have ht := g6c_decode_clock _ c hc
  simp only [g6cCut] at hh
  apply g6c_window P hd
  rw [hd.1]; omega


/-- No catalog word lies below the original odd slice. -/
theorem g6c_var_min_length (m cut : Nat) (q : G6BWord) (hq : g6cVar m cut q) :
    2*m+1≤q.length := by
  rcases hq with ⟨r,a,_,_,he⟩ | ⟨row,a,hl,_,_,he⟩
  · rw [he,g6b_base_name_length]
    exact Nat.le_refl _
  · rw [he,g6b_even_name_length]; omega

theorem g6c_original_prefix {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) (h : Nat) (v : Nat → Bool) (q : G6BWord)
    (hq : q.length<2*m+1) :
    g6bOracle (g6bCatalog m (g6cRowName m plan) (g6cBuild P fixedBits m base plan h)) fixedBits v q = fixedBits q := by
  apply g6b_oracle_fixed
  apply g6c_index_none
  intro hm
  have hh := g6c_var_min_length m _ q ((g6c_catalog_spec P fixedBits m base plan h q).mp hm)
  omega

/-- Earlier prefix, including fixed bits not in the catalog, is preserved
pointwise on the actual embedded lower assignment. -/
theorem g6c_step_agree {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) (j : Nat)
    (old : G4BLower) (g : List Nat) (mask b : List Bool) (q : G6BWord)
    (hq : q.length<2*g6cCut m plan j) :
    let prior := g6cBuild P fixedBits m base plan j
    let p := g6cLayer P fixedBits m plan j prior
    let st := g4dStage (g4dLayerInput (2^m*2^m) prior p)
    g6bOracle (g6bCatalog m (g6cRowName m plan) (.push prior p)) fixedBits
      ((g4cStep st.addr st.K old g mask).val b) q =
    g6bOracle (g6bCatalog m (g6cRowName m plan) prior) fixedBits
      (old.val (g4Embed (g4bProject old.survivors mask) b)) q := by
  let prior := g6cBuild P fixedBits m base plan j
  let p := g6cLayer P fixedBits m plan j prior
  let st := g4dStage (g4dLayerInput (2^m*2^m) prior p)
  let C := g6bCatalog m (g6cRowName m plan) prior
  let D := g6bCatalog m (g6cRowName m plan) (.push prior p)
  change g6bOracle D fixedBits ((g4cStep st.addr st.K old g mask).val b) q =
    g6bOracle C fixedBits (old.val (g4Embed (g4bProject old.survivors mask) b)) q
  letI : Decidable (q ∈ C) := g4dDecidableMem q C
  by_cases hm : q ∈ C
  · exact g6b_old_string_preserved m (g6cRowName m plan) prior p fixedBits old g mask b
      (g6c_catalog_ok P fixedBits m base plan (j+1)) q hm
  · have hn : q ∉ D := fun ht => hm ((g6c_short_not_future P fixedBits m base plan j q hq).mp ht)
    rw [g6b_oracle_fixed _ _ _ _ (g6c_index_none q D hn),g6b_oracle_fixed _ _ _ _ (g6c_index_none q C hm)]

/-- GI1 in physical strings, with one distinguished address even for an
inactive row (then every output bit is false). The domain is the entire
set of suffixes of length |row|. -/
def g6cGIAt {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (row : G6BWord) : Prop :=
  ∃ a, a<2^row.length ∧ ∀ v, v<2^row.length →
    (A (g6bEvenName row v)=true ↔ 0<g6cCountCode P A row ∧ v=a)

def g6cGIThrough {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (cut : Nat) : Prop :=
  ∀ row, 0<row.length → row.length<cut → g6cGIAt P A row

theorem g6c_gi_transfer {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (A C : G6BWord → Bool) (row : G6BWord)
    (he : ∀ q, q.length≤2*row.length → A q=C q) : g6cGIAt P C row → g6cGIAt P A row := by
  rintro ⟨a,ha,h⟩
  have hc := g6c_code_congr P hd A C row (fun q hq => he q (by omega))
  refine ⟨a,ha,?_⟩
  intro v hv
  rw [he _ (by rw [g6b_even_name_length]; exact Nat.le_refl _),hc]
  exact h v hv

theorem g6c_gi_full_suffix {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (row : G6BWord)
    (h : g6cGIAt P A row) : ∃ y : G6BWord, y.length=row.length ∧
      ∀ v : G6BWord, v.length=row.length →
        (A (row++v)=true ↔ 0<g6cCountCode P A row ∧ v=y) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨g6bBits row.length a,g6b_bits_length _ _,?_⟩
  intro v hv
  have hb := g6c_value_bound v
  rw [hv] at hb
  have he : g6bEvenName row (g6bValue v)=row++v := by
    unfold g6bEvenName
    rw [← hv,g6c_bits_complete]
  have hh := h (g6bValue v) hb
  rw [he] at hh
  constructor
  · intro hA
    obtain ⟨hc,ha'⟩ := hh.mp hA
    refine ⟨hc,?_⟩
    rw [← ha',← hv,g6c_bits_complete]
  · rintro ⟨hc,he'⟩
    apply hh.mpr
    refine ⟨hc,?_⟩
    rw [he',g6b_bits_roundtrip _ _ ha]

/-- Base contains just the odd half-slice. All earlier coded rows are in
the fixed background, and their kernels depend only on shorter words. -/
theorem g6c_base_gi {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (fixedBits : G6BWord → Bool) (m : Nat) (base : G4CParams) (plan : Nat → G6CStageParams)
    (v : Nat → Bool) (hfix : g6cGIThrough P fixedBits (2*m+1)) :
    g6cGIThrough P (g6bOracle (g6bCatalog m (g6cRowName m plan) (.base base)) fixedBits v) (2*m+1) := by
  intro row hr hcut
  obtain ⟨a,ha,h⟩ := hfix row hr hcut
  let A := g6bOracle (g6bCatalog m (g6cRowName m plan) (.base base)) fixedBits v
  have hc := g6c_code_congr P hd A fixedBits row (fun q hq =>
    g6c_original_prefix P fixedBits m base plan 0 v q (by omega))
  refine ⟨a,ha,?_⟩
  intro y hy
  have hm : g6bEvenName row y ∉ g6bCatalog m (g6cRowName m plan) (.base base) := by
    intro hm
    obtain ⟨r,u,_,_,he⟩ := (g6c_base_spec m base (g6cRowName m plan) _).mp hm
    have hh := congrArg List.length he
    rw [g6b_even_name_length,g6b_base_name_length] at hh
    omega
  change (A (g6bEvenName row y)=true ↔ 0<g6cCountCode P A row ∧ y=a)
  rw [show A (g6bEvenName row y)=fixedBits (g6bEvenName row y) from
    g6b_oracle_fixed _ _ _ _ (g6c_index_none _ _ hm),hc]
  exact h y hy

/-- New row is correct relative to the newly constructed oracle, not merely
relative to an independently supplied lower truth valuation. -/
theorem g6c_new_row_gi {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (fixedBits : G6BWord → Bool) (m : Nat) (base : G4CParams) (plan : Nat → G6CStageParams) (j : Nat)
    (old : G4BLower) (g : List Nat) (mask b : List Bool) (r : Nat)
    (hband : (plan j).count≤g6cCut m plan j) (hg : markerFit (g6cDomains (g6cStageRows m plan j)) g)
    (hr : r<(g6cStageRows m plan j).length) :
    let prior := g6cBuild P fixedBits m base plan j
    let p := g6cLayer P fixedBits m plan j prior
    let st := g4dStage (g4dLayerInput (2^m*2^m) prior p)
    g6cGIAt P (g6bOracle (g6bCatalog m (g6cRowName m plan) (.push prior p)) fixedBits
      ((g4cStep st.addr st.K old g mask).val b)) (g6cRowName m plan j r) := by
  let prior := g6cBuild P fixedBits m base plan j
  let p := g6cLayer P fixedBits m plan j prior
  let st := g4dStage (g4dLayerInput (2^m*2^m) prior p)
  let row := g6cRowName m plan j r
  let A := g6bOracle (g6bCatalog m (g6cRowName m plan) (.push prior p)) fixedBits ((g4cStep st.addr st.K old g mask).val b)
  let C := g6bOracle (g6bCatalog m (g6cRowName m plan) prior) fixedBits (old.val (g4Embed (g4bProject old.survivors mask) b))
  change g6cGIAt P A row
  have hi : r<p.ds.length := by simpa only [p,g6cLayer,g6cDomains,List.length_map] using hr
  obtain ⟨a,ha,h⟩ := g6b_upper_singleton m (g6cRowName m plan) prior p fixedBits old g mask b
    (g6c_catalog_ok P fixedBits m base plan (j+1)) hg r hi
  have ha' : a<2^row.length := (g6c_domain_range m plan j r a hi).mp ha
  have hh := (g6c_name_range m plan j r hr).2
  have hs : row.length ≤ 2*g6cCut m plan j := by
    change row.length<g6cCut m plan (j+1) at hh
    simp only [g6cCut] at hh
    omega
  have hc := g6c_code_congr P hd A C row (fun q hq => g6c_step_agree P fixedBits m base plan j old g mask b q (by omega))
  have hk : g3bEval (old.val (g4Embed (g4bProject old.survivors mask) b)) (p.K r)=true ↔ 0<g6cCountCode P C row :=
    g6c_kernel_eval P (g6bCatalog m (g6cRowName m plan) prior) fixedBits row _
  refine ⟨a,ha',?_⟩
  intro v hv
  have hv' : v ∈ markerDomain p.ds r := (g6c_domain_range m plan j r v hi).mpr hv
  have he := h v hv'
  have hheight : g6bHeight prior=j := g6c_height P fixedBits m base plan j
  rw [hheight] at he
  change (A (g6bEvenName row v)=true ↔ _ ∧ v=a) at he
  rw [hc]
  exact he.trans ⟨fun hh => ⟨hk.mp hh.1,hh.2⟩,fun hh => ⟨hk.mpr hh.1,hh.2⟩⟩

/-- The GI1 property holds on every physical word in the constructed
finite even window, for every assignment of every supported outcome.
The previous, already fixed background must satisfy GI1 through the
initial cut; no GI1 assumption about the new layers is used. -/
theorem g6c_tower_gi {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (fixedBits : G6BWord → Bool) (m a q : Nat) (base : G4CParams) (plan : Nat → G6CStageParams)
    (hfix : g6cGIThrough P fixedBits (2*m+1)) :
    ∀ h, (∀ j, j<h → (plan j).count≤g6cCut m plan j) → ∀ l, l ∈ g4dDenseLaw a q (2^m) (2^m) (g6cBuild P fixedBits m base plan h) → ∀ b,
    g6cGIThrough P (g6bOracle (g6bCatalog m (g6cRowName m plan) (g6cBuild P fixedBits m base plan h)) fixedBits (l.val b)) (g6cCut m plan h)
  | 0,_,l,_,b => g6c_base_gi P hd fixedBits m base plan (l.val b) hfix
  | j+1,hband,l,hl,b => by
    let prior := g6cBuild P fixedBits m base plan j
    let p := g6cLayer P fixedBits m plan j prior
    let st := g4dStage (g4dLayerInput (2^m*2^m) prior p)
    change l ∈ g4cExtend (2^m) (g4cQ st) st.ds st.addr st.K (g4dDenseLaw a q (2^m) (2^m) prior) at hl
    obtain ⟨old,hold,g,hg,mask,_,rfl⟩ := g4c_extend_member (2^m) (g4cQ st) st.ds st.addr st.K _ l hl
    have hfit : markerFit (g6cDomains (g6cStageRows m plan j)) g := (markerWorlds_mem _ _).mp hg
    intro row hr hcut
    by_cases hprev : row.length<g6cCut m plan j
    · let A := g6bOracle (g6bCatalog m (g6cRowName m plan) (.push prior p)) fixedBits ((g4cStep st.addr st.K old g mask).val b)
      let C := g6bOracle (g6bCatalog m (g6cRowName m plan) prior) fixedBits (old.val (g4Embed (g4bProject old.survivors mask) b))
      change g6cGIAt P A row
      apply g6c_gi_transfer P hd A C row
      · intro word hw
        exact g6c_step_agree P fixedBits m base plan j old g mask b word (by omega)
      · exact g6c_tower_gi P hd fixedBits m a q base plan hfix j (fun k hk => hband k (by omega)) old hold _ row hr hprev
    · have hm : row ∈ g6cStageRows m plan j := (g6c_rows_spec _ _ _).mpr ⟨by omega,hcut⟩
      obtain ⟨r,hr'⟩ := g6b_at_of_mem _ row hm
      have hidx := g6b_at_bound r _ row hr'
      have he : g6cRowName m plan j r=row := by simp only [g6cRowName,hr',Option.getD]
      rw [← he]
      exact g6c_new_row_gi P hd fixedBits m base plan j old g mask b r (hband j (by omega)) hfit hidx

/-! Numerical bridge. Kernel scope and kernel width now come from the
parser, complete catalog and clock, rather than an arbitrary DNF oracle.
The finite numerical inequalities are still explicitly supplied. -/
theorem g6c_layer_scope {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) (j : Nat)
    (hT : g6cCut m plan (j+1)≤(plan j).T+1) :
    let prior := g6cBuild P fixedBits m base plan j
    let p := g6cLayer P fixedBits m plan j prior
    (∀ r, r<p.ds.length → g3bWidth (p.K r) p.T) ∧ g4dKernelScope p (g4dRealSize (2^m*2^m) prior) := by
  let prior := g6cBuild P fixedBits m base plan j
  let p := g6cLayer P fixedBits m plan j prior
  have hk : ∀ r, r<p.ds.length → g3bWidth (p.K r) p.T ∧
      ∀ term, term∈p.K r → ∀ lit, lit∈term → lit.1<g4dRealSize (2^m*2^m) prior := by
    intro r hr
    have hi : r<(g6cStageRows m plan j).length := by simpa only [p,g6cLayer,g6cDomains,List.length_map] using hr
    have hh := (g6c_name_range m plan j r hi).2
    have hl : (g6cRowName m plan j r).length ≤ (plan j).T := by omega
    have hs := g6c_kernel_shape P (g6bCatalog m (g6cRowName m plan) prior) fixedBits (g6cRowName m plan j r) (plan j).T hl
    rw [g6b_catalog_length] at hs
    exact hs
  exact ⟨fun r hr => (hk r hr).1,fun r hr => (hk r hr).2⟩

structure G6CNumeric (p : G4DInput) (minLen : Nat) : Prop where
  depthPos : 0 < p.lower.d
  denPos : 0 < p.lower.den
  widthPos : 1 ≤ p.upper.w
  kernelWidthPos : 1 ≤ p.T
  alphabetPos : 0 < p.L
  minAlphabet : p.L ≤ 2^minLen
  markerMargin : 2*(p.rounds*p.upper.w) ≤ p.L
  termBudget : g4dM p ≤ 2^p.k
  lowerWidth : p.lower.w = p.upper.w*p.T
  lowerBudget : g4LowerBudget (g4dB p) (g4dM p) p.upper.w p.rounds p.upper.H ≤ p.lower.H
  upperDepth : p.upper.d = p.rounds*((p.k+1+p.upper.w)*p.lower.d)
  budget : p.upper.den*g4cC (g4dStage p) ≤ p.upper.num*g4cD (g4dStage p)

theorem g6c_pow_two_mono (a b : Nat) (h : a≤b) : 2^a≤2^b := by
  have he : b=a+(b-a) := by omega
  have hp : 1≤2^(b-a) := positive_nat_power 2 (by decide) (b-a)
  calc
    2^a = 2^a*1 := (Nat.mul_one _).symm
    _ ≤ 2^a*2^(b-a) := Nat.mul_le_mul_left _ hp
    _ = 2^b := by rw [← Nat.pow_add,← he]

theorem g6c_input_ok {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) (j : Nat)
    (hT : g6cCut m plan (j+1)≤(plan j).T+1)
    (hn : let prior := g6cBuild P fixedBits m base plan j
      G6CNumeric (g4dLayerInput (2^m*2^m) prior (g6cLayer P fixedBits m plan j prior)) (g6cCut m plan j)) :
    let prior := g6cBuild P fixedBits m base plan j
    G4DInputOK (g4dLayerInput (2^m*2^m) prior (g6cLayer P fixedBits m plan j prior)) := by
  let prior := g6cBuild P fixedBits m base plan j
  let layer := g6cLayer P fixedBits m plan j prior
  let p := g4dLayerInput (2^m*2^m) prior layer
  change G6CNumeric p (g6cCut m plan j) at hn
  change G4DInputOK p
  refine {
    depthPos := hn.depthPos
    denPos := hn.denPos
    widthPos := hn.widthPos
    kernelWidthPos := hn.kernelWidthPos
    alphabetPos := hn.alphabetPos
    markerND := g6c_domains_nd _
    markerSize := ?_
    markerMargin := hn.markerMargin
    termBudget := hn.termBudget
    lowerWidth := hn.lowerWidth
    lowerBudget := hn.lowerBudget
    upperDepth := hn.upperDepth
    kernelWidth := (g6c_layer_scope P fixedBits m base plan j hT).1
    budget := hn.budget }
  intro r hr
  have hi : r<(g6cStageRows m plan j).length := by
    simpa only [p,g4dLayerInput,g4dDenseInput,layer,g6cLayer,g6cDomains,List.length_map] using hr
  change p.L ≤ (markerDomain (g6cDomains (g6cStageRows m plan j)) r).length
  rw [g6c_domain_at _ _ _ (g6c_name_at m plan j r hi),digitAlphabet_length]
  exact Nat.le_trans hn.minAlphabet (g6c_pow_two_mono _ _ (g6c_name_range m plan j r hi).1)

theorem g6c_build_denseOK {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams)
    : ∀ h,
    (∀ j, j<h → g6cCut m plan (j+1)≤(plan j).T+1) →
    (∀ j, j<h → let prior := g6cBuild P fixedBits m base plan j
      G6CNumeric (g4dLayerInput (2^m*2^m) prior (g6cLayer P fixedBits m plan j prior)) (g6cCut m plan j)) →
    g4dDenseOK (2^m*2^m) (g6cBuild P fixedBits m base plan h)
  | 0,_,_ => True.intro
  | j+1,hT,hnum => ⟨g6c_build_denseOK P fixedBits m base plan j (fun k hk => hT k (by omega)) (fun k hk => hnum k (by omega)),
      g6c_input_ok P fixedBits m base plan j (hT j (by omega)) (hnum j (by omega)),
      (g6c_layer_scope P fixedBits m base plan j (hT j (by omega))).2⟩

/-! Extend an already compatible finite prefix. Odd words are never
changed. For a newly assigned even length use the canonical suffix 0^r.
All shorter queries are evaluated on the previous oracle. -/
def g6cFill {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (r : Nat) : G6BWord → Bool :=
  fun q => if q.length=2*r then
    match g6cTake r q with
    | none => false
    | some (x,y) => decide (0<g6cCountCode P A x ∧ y=g6bBits r 0)
  else A q

theorem g6c_fill_short {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (r : Nat) (q : G6BWord)
    (hq : q.length<2*r) : g6cFill P A r q=A q := by
  have he : q.length≠2*r := by omega
  simp only [g6cFill,ite_eq_right he]

theorem g6c_fill_row {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (A : G6BWord → Bool)
    (row : G6BWord) (hr : 0<row.length) : g6cGIAt P (g6cFill P A row.length) row := by
  have hc := g6c_code_congr P hd (g6cFill P A row.length) A row (fun q hq =>
    g6c_fill_short P A row.length q (by omega))
  have hp := positive_nat_power 2 (by decide) row.length
  refine ⟨0,hp,?_⟩
  intro v hv
  have he : g6cFill P A row.length (g6bEvenName row v) =
      decide (0<g6cCountCode P A row ∧ g6bBits row.length v=g6bBits row.length 0) := by
    unfold g6cFill
    rw [ite_eq_left (g6b_even_name_length row v)]
    unfold g6bEvenName
    rw [g6c_take_roundtrip]
  rw [he,hc]
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := of_decide_eq_true h
    exact ⟨h1,g6b_bits_injective _ _ _ hv hp h2⟩
  · rintro ⟨h1,h2⟩
    subst v
    exact decide_eq_true ⟨h1,rfl⟩

theorem g6c_fill_through {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (A : G6BWord → Bool)
    (r : Nat) (h : g6cGIThrough P A r) : g6cGIThrough P (g6cFill P A r) (r+1) := by
  intro row hr hlen
  by_cases he : row.length=r
  · rw [← he]
    exact g6c_fill_row P hd A row hr
  · have hlt : row.length<r := by omega
    apply g6c_gi_transfer P hd (g6cFill P A r) A row
    · intro q hq
      exact g6c_fill_short P A r q (by omega)
    · exact h row hr hlt

def g6cContinue {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (cut : Nat) : Nat → G6BWord → Bool
  | 0 => A
  | k+1 => g6cFill P (g6cContinue P A cut k) (cut+k)

theorem g6c_continue_gi {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (A : G6BWord → Bool)
    (cut : Nat) (h : g6cGIThrough P A cut) : ∀ k, g6cGIThrough P (g6cContinue P A cut k) (cut+k)
  | 0 => h
  | k+1 => g6c_fill_through P hd _ (cut+k) (g6c_continue_gi P hd A cut h k)

theorem g6c_continue_agree {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (cut : Nat) (q : G6BWord)
    (k : Nat) (hq : q.length<2*(cut+k)) : ∀ extra,
    g6cContinue P A cut (k+extra) q = g6cContinue P A cut k q
  | 0 => rfl
  | e+1 => by
    have he : q.length<2*(cut+(k+e)) := by omega
    change g6cFill P (g6cContinue P A cut (k+e)) (cut+(k+e)) q = _
    rw [g6c_fill_short P _ _ q he]
    exact g6c_continue_agree P A cut q k hq e

/-- Each word is evaluated after a finite number of fills sufficient for
its length. This is an ordinary total function, not an infinite search. -/
def g6cComplete {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (cut : Nat) : G6BWord → Bool :=
  fun q => g6cContinue P A cut (q.length+1) q

theorem g6c_complete_agree {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (cut : Nat) (k : Nat)
    (q : G6BWord) (hq : q.length<2*(cut+k)) : g6cComplete P A cut q=g6cContinue P A cut k q := by
  unfold g6cComplete
  by_cases he : k≤q.length+1
  · have hh : q.length+1=k+(q.length+1-k) := by omega
    rw [hh]
    exact g6c_continue_agree P A cut q k hq _
  · have hh : k=q.length+1+(k-(q.length+1)) := by omega
    have hs : q.length<2*(cut+(q.length+1)) := by omega
    have h := g6c_continue_agree P A cut q (q.length+1) hs (k-(q.length+1))
    rw [← hh] at h
    exact h.symm

theorem g6c_complete_prefix {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (cut : Nat)
    (q : G6BWord) (hq : q.length<2*cut) : g6cComplete P A cut q=A q :=
  g6c_complete_agree P A cut 0 q hq

theorem g6c_complete_gi {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (A : G6BWord → Bool)
    (cut : Nat) (h : g6cGIThrough P A cut) : ∀ row, 0<row.length → g6cGIAt P (g6cComplete P A cut) row := by
  intro row hr
  let k := row.length+1
  have hrow : row.length<cut+k := by dsimp [k]; omega
  have hg := g6c_continue_gi P hd A cut h k row hr hrow
  apply g6c_gi_transfer P hd (g6cComplete P A cut) (g6cContinue P A cut k) row
  · intro q hq
    exact g6c_complete_agree P A cut k q (by omega)
  · exact hg

/-- For a real finite tower outcome, continuation keeps its entire certified
window and satisfies GI1 at all positive row lengths. This is a theorem
about extending one oracle, not yet the countable diagonal construction. -/
theorem g6c_tower_complete {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (fixedBits : G6BWord → Bool) (m a q : Nat) (base : G4CParams) (plan : Nat → G6CStageParams)
    (hfix : g6cGIThrough P fixedBits (2*m+1)) (h : Nat)
    (hband : ∀ j, j<h → (plan j).count≤g6cCut m plan j) (l : G4BLower) (hl : l ∈ g4dDenseLaw a q (2^m) (2^m) (g6cBuild P fixedBits m base plan h)) (b : List Bool) :
    let A := g6bOracle (g6bCatalog m (g6cRowName m plan) (g6cBuild P fixedBits m base plan h)) fixedBits (l.val b)
    let C := g6cComplete P A (g6cCut m plan h)
    (∀ row, 0<row.length → g6cGIAt P C row) ∧ (∀ word, word.length<2*g6cCut m plan h → C word=A word) := by
  exact ⟨g6c_complete_gi P hd _ _ (g6c_tower_gi P hd fixedBits m a q base plan hfix h hband l hl b),
    fun word hw => g6c_complete_prefix P _ _ word hw⟩

/-- The single-window error from G6b1 persists in the canonical compatible
extension. The bounds refer to the same finite tower, not to another cube. -/
theorem g6c_complete_error {σ τ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (A : G6BWord → Bool) (cut m W time p : Nat) (M : τ → G6BAction τ) (c : τ)
    (hgi : g6cGIThrough P A cut) (hW : W<2*cut) (hw : 2*m+1≤W) (hwin : g6bWindowOK M W time c)
    (herr : ¬ ((g6bCount M A time c % (p : Int) ≠ 0) ↔ g6bStringEmpty m A)) :
    let C := g6cComplete P A cut
    (∀ row, 0<row.length → g6cGIAt P C row) ∧
      ¬ ((g6bCount M C time c % (p : Int) ≠ 0) ↔ g6bStringEmpty m C) := by
  refine ⟨g6c_complete_gi P hd A cut hgi,?_⟩
  exact g6b_freeze_error M A (g6cComplete P A cut) W time p m c hwin hw
    (fun word hword => (g6c_complete_prefix P A cut word (by omega)).symm) herr


/-- Complete the actual finite separating witness. Numerical feasibility
and the finite residue check remain explicit; no catalogue, kernel scope,
marker completeness or GI1 extension assumption is supplied. The initial
background is compatible, and the local machine tape discipline is given. -/
theorem g6c_completed_dense_error {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (fixedBits : G6BWord → Bool) (a q L N time p m i h : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) (tower : G4DDenseTower)
    (htower : tower=g6cBuild P fixedBits m base plan h)
    (hN : N=2^m) (hLsize : L=2^m)
    (hfix : g6cGIThrough P fixedBits (2*m+1))
    (hband : ∀ j, j<h → (plan j).count≤g6cCut m plan j)
    (hT : ∀ j, j<h → g6cCut m plan (j+1)≤(plan j).T+1)
    (hnum : ∀ j, j<h → let prior := g6cBuild P fixedBits m base plan j
      G6CNumeric (g4dLayerInput (2^m*2^m) prior (g6cLayer P fixedBits m plan j prior)) (g6cCut m plan j))
    (hwindow : time<2*g6cCut m plan h) (htarget : 2*m+1≤time)
    (ha : a ≤ q) (hq : q ≤ fixedP a q L)
    (hmarg : q*L ≤ 2*fixedQ a q L) (hqpos : 0 < q) (hL : 0 < L) (hB : 0 < fixedQ a q L)
    (hc : 8*a*(g4cBottom (g4eDensePlan N L tower)).w < q)
    (hbudget : (g4cBottom (g4eDensePlan N L tower)).den*
      ((g4cBottom (g4eDensePlan N L tower)).H*((fixedP a q L)^N*
      (8*a*(g4cBottom (g4eDensePlan N L tower)).w)^((g4cBottom (g4eDensePlan N L tower)).d+1))) ≤
      (g4cBottom (g4eDensePlan N L tower)).num*
      (q^(g4cBottom (g4eDensePlan N L tower)).d*(fixedQ a q L)^N*
      (q-8*a*(g4cBottom (g4eDensePlan N L tower)).w)))
    (hden : 0 < (g4dTopParams tower).den) (hquarter : 4*(g4dTopParams tower).num ≤ (g4dTopParams tower).den)
    (hmean : 16*g4eTotal a q L (g4eDensePlan N L tower) < N*g4eKeep a q L (g4eDensePlan N L tower))
    (hgap : 2*(g4eTotal a q L (g4eDensePlan N L tower)*((p-1)*(time*(g4dTopParams tower).d))) <
      N*g4eKeep a q L (g4eDensePlan N L tower))
    (hH : g4dRealSize (N*L) tower ≤ (g4dTopParams tower).H) (hw : 1 ≤ (g4dTopParams tower).w)
    (hcheck : g6bFermatCheck p = true) :
    ∃ l, l ∈ g4dDenseLaw a q L N tower ∧
      g4eSupported a q L N (g4dBaseDecode N L) (g4eDensePlan N L tower) l ∧
      (p-1)*(time*(g4dTopParams tower).d) < g4FreeCount l.survivors ∧
      ∃ b, b.length=g4FreeCount l.survivors ∧
        ∃ C : G6BWord → Bool,
          (∀ row, 0<row.length → g6cGIAt P C row) ∧
          (∀ word, word.length<2*m+1 → C word=fixedBits word) ∧
          (∀ word, word.length<2*g6cCut m plan h → C word=
            g6bOracle (g6bCatalog m (g6cRowName m plan) tower) fixedBits (l.val b) word) ∧
          ¬ ((g6bCount P.step C time (P.initial i (g6cRepeat true m)) % (p : Int) ≠ 0) ↔ g6bStringEmpty m C) := by
  subst N
  subst L
  subst tower
  let tower := g6cBuild P fixedBits m base plan h
  let c := P.initial i (g6cRepeat true m)
  have hp : g4dDenseOK (2^m*2^m) tower := g6c_build_denseOK P fixedBits m base plan h hT hnum
  have hcat : g6bCatalogOK m (g6cRowName m plan) tower := g6c_catalog_ok P fixedBits m base plan h
  obtain ⟨l,hl,hsupp,hdegree,b,hb,herr⟩ := g6b_dense_string_error a q (2^m) (2^m) time p m tower
    P.step c (g6cRowName m plan) fixedBits rfl rfl hp ha hq hmarg hqpos hL hB hc hbudget
    hden hquarter hmean hgap hH hw hcheck hcat
  let A := g6bOracle (g6bCatalog m (g6cRowName m plan) tower) fixedBits (l.val b)
  let C := g6cComplete P A (g6cCut m plan h)
  have hgi : g6cGIThrough P A (g6cCut m plan h) := g6c_tower_gi P hd fixedBits m a q base plan hfix h hband l hl b
  have hwin : g6bWindowOK P.step time time c := by
    apply g6c_window P hd
    change P.tape (P.initial i (g6cRepeat true m))+time≤time
    rw [hd.1,Nat.zero_add]
    exact Nat.le_refl _
  have hC := g6c_complete_error P hd A (g6cCut m plan h) m time time p P.step c hgi hwindow htarget hwin herr
  refine ⟨l,hl,hsupp,hdegree,b,hb,C,hC.1,?_,?_,hC.2⟩
  · intro word hword
    have hcut := g6c_cut_base m plan h
    exact (g6c_complete_prefix P A (g6cCut m plan h) word (by omega)).trans
      (g6c_original_prefix P fixedBits m base plan h (l.val b) word hword)
  · intro word hword
    exact g6c_complete_prefix P A (g6cCut m plan h) word hword


#print axioms g6c_repeat_length
#print axioms g6c_encode_length
#print axioms g6c_unary_roundtrip
#print axioms g6c_take_roundtrip
#print axioms g6c_ones_roundtrip
#print axioms g6c_decode_roundtrip
#print axioms g6c_decode_sound
#print axioms g6c_decode_clock
#print axioms g6c_window
#print axioms g6c_code_window
#print axioms g6c_kernel_eval
#print axioms g6c_kernel_shape
#print axioms g6c_code_congr
#print axioms g6c_value_bound
#print axioms g6c_bits_complete
#print axioms g6c_rows_spec
#print axioms g6c_rows_nodup
#print axioms g6c_domains_nd
#print axioms g6c_domain_at
#print axioms g6c_height
#print axioms g6c_cut_base
#print axioms g6c_name_at
#print axioms g6c_name_range
#print axioms g6c_name_inj
#print axioms g6c_domain_range
#print axioms g6c_stage_catalog
#print axioms g6c_uniform_domain
#print axioms g6c_base_spec
#print axioms g6c_catalog_spec
#print axioms g6c_var_length
#print axioms g6c_catalog_ok
#print axioms g6c_index_none
#print axioms g6c_short_not_future
#print axioms g6c_stage_window
#print axioms g6c_var_min_length
#print axioms g6c_original_prefix
#print axioms g6c_step_agree
#print axioms g6c_gi_transfer
#print axioms g6c_gi_full_suffix
#print axioms g6c_base_gi
#print axioms g6c_new_row_gi
#print axioms g6c_tower_gi
#print axioms g6c_layer_scope
#print axioms g6c_pow_two_mono
#print axioms g6c_input_ok
#print axioms g6c_build_denseOK
#print axioms g6c_fill_short
#print axioms g6c_fill_row
#print axioms g6c_fill_through
#print axioms g6c_continue_gi
#print axioms g6c_continue_agree
#print axioms g6c_complete_agree
#print axioms g6c_complete_prefix
#print axioms g6c_complete_gi
#print axioms g6c_tower_complete
#print axioms g6c_complete_error
#print axioms g6c_completed_dense_error

end GlobalSingletonEncoding


/-! G6c: integer certificates for the exact final numerical contract.
The use of dyadic exponents is deliberately conservative. No real-valued
probability, new tower law, or change of a historical statement is needed.
The analytic existence of these certificates at polynomial clocks is
proved separately; this module checks their finite arithmetic meaning. -/
namespace GlobalSingletonEncoding

/-- Generalized finite Bernoulli estimate, with denominators cleared. -/
theorem g6d_bernoulli (B q : Nat) : ∀ k, k*q≤B+q →
    (B+q)^k*((B+q)-k*q) ≤ B^k*(B+q)
  | 0,_ => by simp
  | k+1,h => by
    have hprod : k*q+q≤B+q := by simpa only [Nat.succ_mul] using h
    have hk : k*q≤B+q := by omega
    have ih := g6d_bernoulli B q k hk
    let x := (B+q)-(k+1)*q
    have hx : x≤B := by dsimp [x]; rw [Nat.succ_mul]; omega
    have he : (B+q)-k*q=x+q := by dsimp [x]; rw [Nat.succ_mul]; omega
    have hs : (B+q)*x≤B*(x+q) := by
      rw [Nat.add_mul,Nat.mul_add]
      exact Nat.add_le_add_left (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left q hx) _
    calc
      _ = (B+q)^k*((B+q)*x) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ (B+q)^k*(B*(x+q)) := Nat.mul_le_mul_left _ hs
      _ = B*((B+q)^k*((B+q)-k*q)) := by rw [he]; ac_rfl
      _ ≤ B*(B^k*(B+q)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem g6d_half_power (B q k : Nat) (hp : 0<B+q) (h : 2*(k*q)≤B+q) :
    (B+q)^k≤2*B^k := by
  have hb := g6d_bernoulli B q k (by omega)
  apply cancel_positive_factor (B+q) _ _ hp
  calc
    _ = (B+q)^k*(B+q) := by ac_rfl
    _ ≤ (B+q)^k*(2*((B+q)-k*q)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((B+q)^k*((B+q)-k*q)) := by ac_rfl
    _ ≤ 2*(B^k*(B+q)) := Nat.mul_le_mul_left _ hb
    _ = _ := by ac_rfl

theorem g6d_kappa_even (v : Nat) (hv : 0<v) :
    (2*v+1)^(2*v+1)≤(8*(2*v))*(2*v)^(2*v) := by
  let w := 2*v
  have hw : 1≤w := by dsimp [w]; omega
  have h := g6d_half_power w 1 v (by omega) (by dsimp [w]; omega)
  have hh : (w+1)^w≤4*w^w := by
    change (w+1)^(2*v)≤4*w^(2*v)
    rw [bt_pow_blocks (w+1) v 2,bt_pow_blocks w v 2]
    have h2 := tc_pow_mono _ _ h 2
    rw [power_product] at h2
    exact h2
  change (w+1)^(w+1)≤(8*w)*w^w
  rw [Nat.pow_succ]
  calc
    _ ≤ (4*w^w)*(w+1) := Nat.mul_le_mul_right _ hh
    _ = (4*(w+1))*w^w := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem g6d_kappa_dyadic (u s : Nat) (hu : 1≤u) :
    (2^u+1)^((2^u+1)*s)≤(8*2^u)^s*(2^u)^((2^u)*s) := by
  let w := 2^u
  have he : w=2*2^(u-1) := by
    dsimp [w]
    calc
      2^u = 2^((u-1)+1) := by congr 1; omega
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  have hv : 0<2^(u-1) := positive_nat_power 2 (by decide) _
  have hk : (w+1)^(w+1)≤(8*w)*w^w := by rw [he]; exact g6d_kappa_even _ hv
  change (w+1)^((w+1)*s)≤(8*w)^s*w^(w*s)
  rw [Nat.mul_comm (w+1) s,Nat.mul_comm w s,bt_pow_blocks (w+1) (w+1) s,bt_pow_blocks w w s]
  have h := tc_pow_mono _ _ hk s
  rw [power_product] at h
  exact h

/-- Three charges of at most one quarter of the same budget. -/
theorem g6d_three_charges (E F a b Z J : Nat)
    (h1 : 4*E*b≤F*a) (h2 : 4*E*b*J≤Z*a) (h3 : 4*E≤F) :
    E*(b*(F*J+Z)+Z*a)≤F*Z*a := by
  have h : 4*(E*(b*(F*J+Z)+Z*a))≤3*(F*Z*a) := by
    calc
      _ = F*(4*E*b*J)+Z*(4*E*b)+(Z*a)*(4*E) := by
        simp only [Nat.mul_add]; ac_rfl
      _ ≤ F*(Z*a)+Z*(F*a)+(Z*a)*F :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left F h2) (Nat.mul_le_mul_left Z h1)) (Nat.mul_le_mul_left _ h3)
      _ = _ := by
        rw [show (3 : Nat)=1+1+1 by decide,Nat.add_mul,Nat.add_mul,Nat.one_mul]
        ac_rfl
  omega

theorem g6d_layer_budget (u s H E L : Nat) (hu : 1≤u)
    (hs : 4*E*H≤2^s) (hL : 64*2^u*2^u≤L) :
    let w := 2^u
    let F := E*4*(8*w)^s
    let a := w^(w*s)
    let b := (w+1)^((w+1)*s)
    E*(b*(F*(H*(4*w)^s)+L^s)+L^s*a)≤F*L^s*a := by
  let w := 2^u
  let F := E*4*(8*w)^s
  let a := w^(w*s)
  let b := (w+1)^((w+1)*s)
  have hb : b≤(8*w)^s*a := g6d_kappa_dyadic u s hu
  have h1 : 4*E*b≤F*a := by
    calc
      _ ≤ (4*E)*((8*w)^s*a) := Nat.mul_le_mul_left _ hb
      _ = _ := by dsimp [F]; ac_rfl
  have hpow : 2^s*((8*w)^s*(4*w)^s)≤L^s := by
    rw [← power_product,← power_product]
    apply tc_pow_mono
    calc
      _ = 64*w*w := by ac_rfl
      _ ≤ _ := hL
  have h2 : 4*E*b*(H*(4*w)^s)≤L^s*a := by
    calc
      _ ≤ (4*E)*((8*w)^s*a)*(H*(4*w)^s) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
      _ = ((4*E*H)*((8*w)^s*(4*w)^s))*a := by ac_rfl
      _ ≤ (2^s*((8*w)^s*(4*w)^s))*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
      _ ≤ _ := Nat.mul_le_mul_right _ hpow
  have hpos : 1≤(8*w)^s := positive_nat_power _ (Nat.mul_pos (by decide) (positive_nat_power 2 (by decide) u)) s
  have h3 : 4*E≤F := by
    calc
      _ = (E*4)*1 := by simp only [Nat.mul_one]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hpos
  exact g6d_three_charges E F a b (L^s) (H*(4*w)^s) h1 h2 h3

/-- The conservative tagged lower-family budget, not the old smaller bound. -/
theorem g6d_term_bound (B beta w : Nat) (hB : B≤2^beta) :
    (2*B+1)^w≤2^((beta+2)*w) := by
  have hpos := positive_nat_power 2 (by decide) beta
  have h : 2*B+1≤2^(beta+2) := by
    rw [Nat.pow_add 2 beta 2]
    change 2*B+1≤2^beta*4
    omega
  have he := tc_pow_mono _ _ h w
  rw [← bt_pow_blocks, Nat.mul_comm w (beta+2)] at he
  exact he

theorem g6d_family_bound (B beta w s b : Nat) (hB : B≤2^beta) (hw : 1≤w) :
    g4LowerBudget B ((2*B+1)^w) w s (2^b)≤
      2^(b+(beta+2)*((w+1)*s+w)+2) := by
  let k := (beta+2)*w
  let v := (beta+2)*((w+1)*s)
  have hk : (2*B+1)^w≤2^k := g6d_term_bound B beta w hB
  have hv : (2*B+1)^((w+1)*s)≤2^v := g6d_term_bound B beta _ hB
  have hp : 1≤2^k := positive_nat_power 2 (by decide) k
  have hm : (2*B+1)^w+1≤2^(k+1) := by rw [Nat.pow_succ]; omega
  have hprod : (2*B+1)^((w+1)*s)*((2*B+1)^w+1)≤2^(v+k+1) := by
    calc
      _ ≤ 2^v*2^(k+1) := Nat.mul_le_mul hv hm
      _ = _ := by rw [← Nat.pow_add]; congr 1
  have hkb : beta≤k := by
    have he := Nat.mul_le_mul_left (beta+2) hw
    simp only [Nat.mul_one] at he
    dsimp [k]; omega
  have hsmall : B≤2^(v+k+1) := Nat.le_trans hB (g6c_pow_two_mono _ _ (by omega))
  unfold g4LowerBudget
  calc
    _ ≤ 2^b*(2^(v+k+1)+2^(v+k+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add hsmall hprod)
    _ = 2^b*2^(v+k+2) := by rw [show v+k+2=(v+k+1)+1 by omega, Nat.pow_succ _ (v+k+1),Nat.mul_succ,Nat.mul_one]
    _ = _ := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [v,k]
      rw [Nat.mul_add]
      omega

/-- Base estimate: a block of one quarter of the base row count costs at
most a factor two. Four blocks give a constant 16, without exp or Real. -/
theorem g6d_base_ratio (A B q k : Nat) (he : A=B+q) (hp : 0<A) (hh : 2*(k*q)≤A) :
    A^(4*k)≤16*B^(4*k) := by
  subst A
  have hb := g6d_half_power B q k hp hh
  rw [bt_pow_blocks (B+q) k 4,bt_pow_blocks B k 4]
  have h := tc_pow_mono _ _ hb 4
  rw [power_product] at h
  exact h

theorem g6d_base_budget_arith (A B N q c H E d : Nat)
    (hratio : A^N≤16*B^N) (hhalf : 2*c≤q) (hsize : 16*H*E≤2^d) :
    E*(H*(A^N*c^(d+1)))≤q^d*B^N*(q-c) := by
  have hp := tc_pow_mono _ _ hhalf (d+1)
  rw [power_product,Nat.pow_succ 2 d,Nat.pow_succ q d] at hp
  have hq : q≤2*(q-c) := by omega
  have hc : 16*H*E*c^(d+1)≤q^d*(q-c) := by
    have hh : 2*(16*H*E*c^(d+1))≤2*(q^d*(q-c)) := by
      calc
        _ ≤ 2*(2^d*c^(d+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsize)
        _ = (2^d*2)*c^(d+1) := by ac_rfl
        _ ≤ q^d*q := hp
        _ ≤ q^d*(2*(q-c)) := Nat.mul_le_mul_left _ hq
        _ = _ := by ac_rfl
    omega
  calc
    _ ≤ E*(H*((16*B^N)*c^(d+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hratio))
    _ = B^N*(16*H*E*c^(d+1)) := by ac_rfl
    _ ≤ B^N*(q^d*(q-c)) := Nat.mul_le_mul_left _ hc
    _ = _ := by ac_rfl

/-! Exact catalog size bound independent of the particular row kernels. -/
theorem g6d_domain_mass (rows : List G6BWord) :
    massSum List.length (g6cDomains rows)=massSum (fun w => 2^w.length) rows := by
  unfold g6cDomains
  rw [massSum_map]
  apply massSum_congr
  intro w _
  exact digitAlphabet_length _

theorem g6d_one_length_mass (r : Nat) :
    massSum (fun w : G6BWord => 2^w.length) (finiteWords [false,true] r)=2^(2*r) := by
  calc
    _ = massSum (fun _ : G6BWord => 2^r) (finiteWords [false,true] r) := by
      apply massSum_congr
      intro w hw
      rw [((finiteWords_mem [false,true] r w).mp hw).1]
    _ = 2^(2*r) := by
      rw [massSum_const,finiteWords_length]
      change 2^r*2^r=2^(2*r)
      rw [← Nat.pow_add]; congr 1; omega

theorem g6d_band_mass (lo : Nat) : ∀ k,
    massSum (fun w : G6BWord => 2^w.length) (g6cRows lo k)+2^(2*lo)≤2^(2*(lo+k))
  | 0 => by simp [g6cRows,massSum]
  | k+1 => by
    have ih := g6d_band_mass lo k
    rw [g6cRows,massSum_append,g6d_one_length_mass]
    rw [show 2*(lo+(k+1))=2*(lo+k)+2 by omega,Nat.pow_add]
    change _≤2^(2*(lo+k))*4
    omega

theorem g6d_size_bound {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) : ∀ h,
    g4dRealSize (2^m*2^m) (g6cBuild P fixedBits m base plan h)+1≤2^(2*g6cCut m plan h)
  | 0 => by
    change 2^m*2^m+1≤2^(2*(2*m+1))
    rw [← Nat.pow_add]
    have hp := positive_nat_power 2 (by decide) (m+m)
    have hm : 2^(m+m)+1≤2^(m+m+1) := by rw [Nat.pow_succ]; omega
    exact Nat.le_trans hm (g6c_pow_two_mono _ _ (by omega))
  | j+1 => by
    have ih := g6d_size_bound P fixedBits m base plan j
    change g4dRealSize (2^m*2^m) (g6cBuild P fixedBits m base plan j)+
      (g4dRows 0 (g6cDomains (g6cStageRows m plan j))).length+1≤2^(2*g6cCut m plan (j+1))
    rw [g4d_rows_length,g6d_domain_mass]
    have hh := g6d_band_mass (g6cCut m plan j) (plan j).count
    change massSum (fun w : G6BWord => 2^w.length) (g6cStageRows m plan j)+2^(2*g6cCut m plan j)≤2^(2*g6cCut m plan (j+1)) at hh
    omega

theorem g6d_input_B_exact {σ : Type} (P : G6CProgram σ) (fixedBits : G6BWord → Bool) (m : Nat)
    (base : G4CParams) (plan : Nat → G6CStageParams) (j : Nat) :
    g4dB (g4dLayerInput (2^m*2^m) (g6cBuild P fixedBits m base plan j)
      (g6cLayer P fixedBits m plan j (g6cBuild P fixedBits m base plan j)))=
      g4dRealSize (2^m*2^m) (g6cBuild P fixedBits m base plan (j+1))+1 := by
  unfold g4dLayerInput
  rw [g4d_dense_input_B]
  simp only [g6cBuild,g4dRealSize,g4d_rows_length]

/-! A compact exponent certificate. Only small arithmetic relations are
required of the proposed profiles; the gigantic H/den/L values need not
be explicitly enumerated in the external certificate generator. -/
structure G6DProfile where
  familyExp : Nat
  widthExp : Nat
  errorExp : Nat
  depth : Nat
  depthExp : Nat
  roundExp : Nat
  factorExp : Nat

def g6dParams (z : G6DProfile) : G4CParams :=
  ⟨2^z.familyExp,2^z.widthExp,z.depth,2^z.errorExp,1⟩

def g6dRounds (z : G6DProfile) : Nat := z.familyExp+z.errorExp+2

def g6dK (beta : Nat) (z : G6DProfile) : Nat := (beta+2)*2^z.widthExp

def g6dFactor (beta : Nat) (z : G6DProfile) : Nat := g6dK beta z+1+2^z.widthExp

structure G6DStep (m beta t : Nat) (lo hi : G6DProfile) : Prop where
  family : lo.familyExp=hi.familyExp+(beta+2)*((2^hi.widthExp+1)*g6dRounds hi+2^hi.widthExp)+2
  width : lo.widthExp=hi.widthExp+t
  error : lo.errorExp=hi.errorExp+2+(3+hi.widthExp)*g6dRounds hi
  depth : hi.depth=g6dRounds hi*(g6dFactor beta hi*lo.depth)
  roundBound : g6dRounds hi≤2^hi.roundExp
  factorBound : g6dFactor beta hi≤2^hi.factorExp
  marker : 1+hi.roundExp+hi.widthExp≤m
  kappa : 6+2*hi.widthExp≤m

def g6dQbase (z : G6DProfile) : Nat := 2^(5+2*z.widthExp)

theorem g6d_qbase_eq (z : G6DProfile) : g6dQbase z=32*2^z.widthExp*2^z.widthExp := by
  unfold g6dQbase
  rw [show 5+2*z.widthExp=5+z.widthExp+z.widthExp by omega,Nat.pow_add,Nat.pow_add] <;> rfl

theorem g6d_pow2_scale (a b : Nat) : 2^a*2^b=2^(a+b) := (Nat.pow_add 2 a b).symm

theorem g6d_budget_powers (lo hi : G6DProfile) (m beta t : Nat) (h : G6DStep m beta t lo hi) :
    2^lo.errorExp=2^hi.errorExp*4*(8*2^hi.widthExp)^(g6dRounds hi) := by
  rw [h.error,Nat.pow_add 2 (hi.errorExp+2),Nat.pow_add 2 hi.errorExp 2,
    Nat.mul_comm (3+hi.widthExp) (g6dRounds hi),bt_pow_blocks 2 (3+hi.widthExp) (g6dRounds hi),Nat.pow_add 2 3 hi.widthExp] <;> rfl

/-- All numeric fields required by the *actual* constructed input. -/
theorem g6d_input_certificate (m beta t minLen : Nat) (lo hi : G6DProfile)
    (ds : MarkerDomains) (offset : Nat) (K : Nat → G3BDNF)
    (hs : G6DStep m beta t lo hi) (hw : 1≤hi.widthExp) (hd : 0<lo.depth) (hm : m≤minLen)
    (hB : g4dB (g4dDenseInput (g6dParams lo) (g6dParams hi) ds offset K
       (g6dK beta hi) (g6dRounds hi) (2^m) (2^t))≤2^beta) :
    G6CNumeric (g4dDenseInput (g6dParams lo) (g6dParams hi) ds offset K
      (g6dK beta hi) (g6dRounds hi) (2^m) (2^t)) minLen := by
  let p := g4dDenseInput (g6dParams lo) (g6dParams hi) ds offset K (g6dK beta hi) (g6dRounds hi) (2^m) (2^t)
  let B := g4dB p
  let w := 2^hi.widthExp
  let s := g6dRounds hi
  let H := 2^hi.familyExp
  let E := 2^hi.errorExp
  have hw' : 1≤w := positive_nat_power 2 (by decide) _
  have hM : 2*(s*w)≤2^m := by
    calc
      _ ≤ 2*(2^hi.roundExp*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs.roundBound)
      _ = 2^(1+hi.roundExp+hi.widthExp) := by
        change 2*(2^hi.roundExp*2^hi.widthExp)=2^(1+hi.roundExp+hi.widthExp)
        rw [Nat.pow_add,Nat.pow_add]
        change 2*(2^hi.roundExp*2^hi.widthExp)=(2*2^hi.roundExp)*2^hi.widthExp
        ac_rfl
      _ ≤ _ := g6c_pow_two_mono _ _ hs.marker
  have hL : 64*2^hi.widthExp*2^hi.widthExp≤2^m := by
    calc
      _ = 2^(6+2*hi.widthExp) := by rw [show 6+2*hi.widthExp=6+hi.widthExp+hi.widthExp by omega,Nat.pow_add,Nat.pow_add]
      _ ≤ _ := g6c_pow_two_mono _ _ hs.kappa
  have hround : 4*E*H≤2^s := by
    change 4*2^hi.errorExp*2^hi.familyExp≤2^(hi.familyExp+hi.errorExp+2)
    apply Nat.le_of_eq
    rw [Nat.pow_add,Nat.pow_add]
    change 4*2^hi.errorExp*2^hi.familyExp=2^hi.familyExp*2^hi.errorExp*4
    ac_rfl
  change G6CNumeric p minLen
  refine {
    depthPos := hd
    denPos := positive_nat_power 2 (by decide) _
    widthPos := hw'
    kernelWidthPos := positive_nat_power 2 (by decide) _
    alphabetPos := positive_nat_power 2 (by decide) _
    minAlphabet := g6c_pow_two_mono _ _ hm
    markerMargin := hM
    termBudget := g6d_term_bound B beta w hB
    lowerWidth := ?_
    lowerBudget := ?_
    upperDepth := hs.depth
    budget := ?_ }
  · change 2^lo.widthExp=2^hi.widthExp*2^t
    rw [hs.width,Nat.pow_add]
  · change g4LowerBudget B ((2*B+1)^w) w s H≤2^lo.familyExp
    rw [hs.family]
    exact g6d_family_bound B beta w s hi.familyExp hB hw'
  · simp only [p,g4dStage,g4dDenseInput,g6dParams,g4cC,g4cD,Nat.mul_one,Nat.one_mul]
    change E*((w+1)^((w+1)*s)*(2^lo.errorExp*(H*(4*w)^s)+(2^m)^s)+(2^m)^s*w^(w*s))≤
      2^lo.errorExp*(2^m)^s*w^(w*s)
    rw [g6d_budget_powers lo hi m beta t hs]
    exact g6d_layer_budget hi.widthExp s H E (2^m) hw hround hL

/-- Base conditions in exactly the G6b2 contract. -/
theorem g6d_base_certificate (m : Nat) (z : G6DProfile) (hm : 2≤m)
    (hd : z.familyExp+z.errorExp+6≤z.depth) :
    let N := 2^m
    let q := g6dQbase z
    let w := 2^z.widthExp
    let A := fixedP 1 q N
    let B := fixedQ 1 q N
    1≤q ∧ q≤A ∧ q*N≤2*B ∧ 0<q ∧ 0<N ∧ 0<B ∧ 8*w<q ∧
      2^z.errorExp*(2^z.familyExp*(A^N*(8*w)^(z.depth+1)))≤q^z.depth*B^N*(q-8*w) := by
  let N := 2^m
  let q := g6dQbase z
  let w := 2^z.widthExp
  let A := fixedP 1 q N
  let B := fixedQ 1 q N
  let k := 2^(m-2)
  have hN : 4≤N := g6c_pow_two_mono 2 m hm
  have hq : 4≤q := g6c_pow_two_mono 2 _ (by omega)
  have hw : 1≤w := positive_nat_power 2 (by decide) _
  have hqEq : q=32*w*w := g6d_qbase_eq z
  have hAN : A+N=q*N := by
    change (q-1)*N+N=q*N
    calc
      _ = (q-1)*N+1*N := by rw [Nat.one_mul]
      _ = _ := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 1≤q)]
  have h1 := Nat.mul_le_mul_right N hq
  have h2 := Nat.mul_le_mul_left q hN
  have hA : q≤A := by omega
  have hBA : B+q=A := Nat.sub_add_cancel hA
  have hmargin : q*N≤2*B := by omega
  have hB : 0<B := by
    have hqN := Nat.mul_pos (show 0<q by omega) (show 0<N by omega)
    omega
  have hNk : N=4*k := by
    change 2^m=4*2^(m-2)
    calc
      _ = 2^(2+(m-2)) := by congr 1; omega
      _ = _ := by rw [Nat.pow_add] <;> rfl
  have hhalf : 2*(k*q)≤A := by
    have hmul : N*q=4*(k*q) := by rw [hNk]; ac_rfl
    have hqN : q*N=N*q := Nat.mul_comm _ _
    omega
  have hratio : A^N≤16*B^N := by
    rw [hNk]
    exact g6d_base_ratio A B q k hBA.symm (by omega) hhalf
  have hc : 2*(8*w)≤q := by
    rw [hqEq]
    have hh := Nat.mul_le_mul_left (32*w) hw
    simp only [Nat.mul_one] at hh
    omega
  have hsize : 16*2^z.familyExp*2^z.errorExp≤2^z.depth := by
    calc
      _ = 2^(4+z.familyExp+z.errorExp) := by rw [Nat.pow_add,Nat.pow_add] <;> rfl
      _ ≤ _ := g6c_pow_two_mono _ _ (by omega)
  refine ⟨by omega,hA,hmargin,by omega,by omega,hB,?_,?_⟩
  · omega
  · exact g6d_base_budget_arith A B N q (8*w) (2^z.familyExp) (2^z.errorExp) z.depth hratio hc hsize

/-! Full doubling bands, conservative but polynomial in the original clock.
A minimal number of bands is selected analytically or by the generator. -/
def g6dCut (m j : Nat) : Nat := (2*m+1)*2^j

def g6dBeta (m h : Nat) : Nat := 2*g6dCut m h

def g6dPlan (m h t : Nat) (f : Nat → G6DProfile) (j : Nat) : G6CStageParams :=
  ⟨g6dCut m j,g6dParams (f (j+1)),g6dK (g6dBeta m h) (f (j+1)),g6dRounds (f (j+1)),2^m,2^t⟩

theorem g6d_cut_exact (m h t : Nat) (f : Nat → G6DProfile) : ∀ j,
    g6cCut m (g6dPlan m h t f) j=g6dCut m j
  | 0 => by simp [g6cCut,g6dCut]
  | j+1 => by
    simp only [g6cCut,g6dPlan,g6d_cut_exact m h t f j,g6dCut,Nat.pow_succ]
    rw [← Nat.mul_assoc,Nat.mul_succ,Nat.mul_one]

theorem g6d_cut_mono (m i j : Nat) (h : i≤j) : g6dCut m i≤g6dCut m j :=
  Nat.mul_le_mul_left _ (g6c_pow_two_mono i j h)

theorem g6d_top_exact {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (m h t : Nat)
    (f : Nat → G6DProfile) (j : Nat) :
    g4dTopParams (g6cBuild P A m (g6dParams (f 0)) (g6dPlan m h t f) j)=g6dParams (f j) := by
  cases j <;> rfl

theorem g6d_bottom_exact {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (m h t : Nat)
    (f : Nat → G6DProfile) : ∀ j,
    g4cBottom (g4eDensePlan (2^m) (2^m) (g6cBuild P A m (g6dParams (f 0)) (g6dPlan m h t f) j))=g6dParams (f 0)
  | 0 => rfl
  | j+1 => g6d_bottom_exact P A m h t f j

theorem g6d_real_input_numeric {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (m h t : Nat)
    (f : Nat → G6DProfile) (j : Nat) (hj : j<h)
    (hs : G6DStep m (g6dBeta m h) t (f j) (f (j+1))) (hw : 1≤(f (j+1)).widthExp) (hd : 0<(f j).depth) :
    let plan := g6dPlan m h t f
    let base := g6dParams (f 0)
    let prior := g6cBuild P A m base plan j
    G6CNumeric (g4dLayerInput (2^m*2^m) prior (g6cLayer P A m plan j prior)) (g6cCut m plan j) := by
  let plan := g6dPlan m h t f
  let base := g6dParams (f 0)
  let prior := g6cBuild P A m base plan j
  let layer := g6cLayer P A m plan j prior
  have hB := g6d_input_B_exact P A m base plan j
  have hsize := g6d_size_bound P A m base plan (j+1)
  have hb : g4dB (g4dLayerInput (2^m*2^m) prior layer)≤2^(g6dBeta m h) := by
    rw [show g4dB (g4dLayerInput (2^m*2^m) prior layer)=_ from hB]
    apply Nat.le_trans hsize
    rw [g6d_cut_exact m h t f (j+1)]
    apply g6c_pow_two_mono
    exact Nat.mul_le_mul_left _ (g6d_cut_mono m (j+1) h (by omega))
  have hm : m≤g6cCut m plan j := by have hh := g6c_cut_base m plan j; omega
  change G6CNumeric (g4dLayerInput (2^m*2^m) prior layer) (g6cCut m plan j)
  unfold g4dLayerInput at hb ⊢
  rw [g6d_top_exact P A m h t f j] at hb ⊢
  exact g6d_input_certificate m (g6dBeta m h) t _ (f j) (f (j+1)) layer.ds
    (g4dRealSize (2^m*2^m) prior) layer.K hs hw hd hm hb

def g6dSurvExp (f : Nat → G6DProfile) : Nat → Nat
  | 0 => 5+2*(f 0).widthExp
  | j+1 => g6dSurvExp f j+2+(f (j+1)).factorExp+(f j).depthExp

theorem g6d_total_bound {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (m h t : Nat) (f : Nat → G6DProfile)
    (hd : ∀ j, j≤h → 0<(f j).depth) (hdlog : ∀ j, j≤h → (f j).depth≤2^(f j).depthExp)
    (hs : ∀ j, j<h → G6DStep m (g6dBeta m h) t (f j) (f (j+1))) :
    ∀ j, j≤h → g4eTotal 1 (g6dQbase (f 0)) (2^m)
      (g4eDensePlan (2^m) (2^m) (g6cBuild P A m (g6dParams (f 0)) (g6dPlan m h t f) j))≤
      (2^m*2^m)*2^(g6dSurvExp f j) := by
  intro j
  induction j with
  | zero =>
    intro _
    change g4eTotal 1 (g6dQbase (f 0)) (2^m) (.base (g6dParams (f 0)))≤_
    rw [g4e_total_base 1 (g6dQbase (f 0)) (2^m) (g6dParams (f 0)) (positive_nat_power 2 (by decide) _)]
    unfold rowDenominator g6dSurvExp g6dQbase
    exact Nat.le_of_eq (by ac_rfl)
  | succ j ih =>
    intro hj
    let prior := g6cBuild P A m (g6dParams (f 0)) (g6dPlan m h t f) j
    let layer := g6cLayer P A m (g6dPlan m h t f) j prior
    let st := g4dStage (g4dLayerInput (2^m*2^m) prior layer)
    let old := g4eDensePlan (2^m) (2^m) prior
    let q := g6dQbase (f 0)
    have hq : g4cQ st=4*(g6dFactor (g6dBeta m h) (f (j+1))*(f j).depth) := by
      unfold st g4cQ g4dStage g4dLayerInput g4dDenseInput
      rw [g6d_top_exact P A m h t f j] <;> rfl
    have hpos : 1≤g4cQ st := by
      rw [hq]
      have hf : 0 < g6dFactor (g6dBeta m h) (f (j+1)) := Nat.add_pos_left (Nat.zero_lt_succ _) _
      exact Nat.mul_pos (by decide) (Nat.mul_pos hf (hd j (Nat.le_trans (Nat.le_succ _) hj)))
    have hqbound : g4cQ st≤2^(2+(f (j+1)).factorExp+(f j).depthExp) := by
      rw [hq]
      calc
        _ ≤ 4*(2^(f (j+1)).factorExp*2^(f j).depthExp) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (hs j (by omega)).factorBound (hdlog j (by omega)))
        _ = _ := by
          rw [Nat.pow_add,Nat.pow_add]
          change 4*(2^(f (j+1)).factorExp*2^(f j).depthExp)=4*2^(f (j+1)).factorExp*2^(f j).depthExp
          ac_rfl
    change g4eTotal 1 q (2^m) (.push old st)≤_
    rw [g4e_total_step _ _ _ _ _ hpos]
    calc
      _ ≤ ((2^m*2^m)*2^(g6dSurvExp f j))*2^(2+(f (j+1)).factorExp+(f j).depthExp) :=
        Nat.mul_le_mul (ih (by omega)) hqbound
      _ = _ := by simp only [g6dSurvExp,← Nat.pow_add,Nat.add_assoc]

/-- The final two strict inequalities from exponent upper bounds. -/
theorem g6d_gap_arith (N S total keep E G D : Nat) (hN : N=2^S) (hp : 0<keep)
    (ht : total≤keep*2^E) (hd : D≤2^G) (hm : E+5≤S) (hg : E+G+2≤S) :
    16*total<N*keep ∧ 2*(total*D)<N*keep := by
  subst N
  have h1 : 16*2^E<2^S := by
    have h := g6c_pow_two_mono (E+5) S hm
    rw [Nat.pow_add] at h
    have hp' := positive_nat_power 2 (by decide) E
    change 2^E*32≤2^S at h
    omega
  have h2 : 2*(2^E*2^G)<2^S := by
    have h := g6c_pow_two_mono (E+G+2) S hg
    rw [Nat.pow_add, Nat.pow_add] at h
    have hp' := Nat.mul_pos (positive_nat_power 2 (by decide) E) (positive_nat_power 2 (by decide) G)
    change (2^E*2^G)*4≤2^S at h
    omega
  constructor
  · calc
      _ ≤ 16*(keep*2^E) := Nat.mul_le_mul_left _ ht
      _ = (16*2^E)*keep := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right h1 hp
  · calc
      _ ≤ 2*((keep*2^E)*2^G) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ht hd)
      _ = (2*(2^E*2^G))*keep := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right h2 hp

/-- A factored depth certificate needs no huge explicit depth power. -/
theorem g6d_depth_log_step (m beta t : Nat) (lo hi : G6DProfile) (hs : G6DStep m beta t lo hi)
    (hl : lo.depth≤2^lo.depthExp) (hh : lo.depthExp+hi.roundExp+hi.factorExp≤hi.depthExp) :
    hi.depth≤2^hi.depthExp := by
  rw [hs.depth]
  calc
    _ ≤ 2^hi.roundExp*(2^hi.factorExp*2^lo.depthExp) := Nat.mul_le_mul hs.roundBound (Nat.mul_le_mul hs.factorBound hl)
    _ = 2^(lo.depthExp+hi.roundExp+hi.factorExp) := by
      simp only [← Nat.pow_add]
      congr 1; omega
    _ ≤ _ := g6c_pow_two_mono _ _ hh

theorem g6d_depth_logs (m beta t h : Nat) (f : Nat → G6DProfile)
    (hbase : (f 0).depth≤2^(f 0).depthExp)
    (hs : ∀ j, j<h → G6DStep m beta t (f j) (f (j+1)))
    (hlog : ∀ j, j<h → (f j).depthExp+(f (j+1)).roundExp+(f (j+1)).factorExp≤(f (j+1)).depthExp) :
    ∀ j, j≤h → (f j).depth≤2^(f j).depthExp := by
  intro j
  induction j with
  | zero => intro _; exact hbase
  | succ j ih =>
    intro hj
    exact g6d_depth_log_step m beta t (f j) (f (j+1)) (hs j (by omega)) (ih (by omega)) (hlog j (by omega))

structure G6DCertificate (m h t time p pExp timeExp : Nat) (f : Nat → G6DProfile) : Prop where
  baseSize : 2≤m
  target : 2*m+1≤time
  window : time<2*g6dCut m h
  kernel : g6dCut m h≤2^t
  topFamily : g6dBeta m h≤(f h).familyExp
  topError : 2≤(f h).errorExp
  width : ∀ j, j≤h → 1≤(f j).widthExp
  depth : ∀ j, j≤h → 0<(f j).depth
  baseLog : (f 0).depth≤2^(f 0).depthExp
  depthLogStep : ∀ j, j<h → (f j).depthExp+(f (j+1)).roundExp+(f (j+1)).factorExp≤(f (j+1)).depthExp
  baseDepth : (f 0).familyExp+(f 0).errorExp+6≤(f 0).depth
  steps : ∀ j, j<h → G6DStep m (g6dBeta m h) t (f j) (f (j+1))
  primeBound : p-1≤2^pExp
  timeBound : time≤2^timeExp
  mean : g6dSurvExp f h+5≤m
  gap : g6dSurvExp f h+(pExp+timeExp+(f h).depthExp)+2≤m

/-- Apply the exact old 909-report theorem. The only quantitative input is
now a certificate consisting of the stated exponent recurrences/margins.
No G6CNumeric field or probability/degree gap is supplied separately. -/
theorem g6d_certified_error {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (A : G6BWord → Bool)
    (m h t time p i pExp timeExp : Nat) (f : Nat → G6DProfile)
    (cert : G6DCertificate m h t time p pExp timeExp f)
    (hfix : g6cGIThrough P A (2*m+1)) (hcheck : g6bFermatCheck p=true) :
    ∃ C : G6BWord → Bool,
      (∀ row, 0<row.length → g6cGIAt P C row) ∧
      (∀ word, word.length<2*m+1 → C word=A word) ∧
      ¬ ((g6bCount P.step C time (P.initial i (g6cRepeat true m)) % (p : Int) ≠ 0) ↔ g6bStringEmpty m C) := by
  let base := g6dParams (f 0)
  let plan := g6dPlan m h t f
  let tower := g6cBuild P A m base plan h
  let q := g6dQbase (f 0)
  let N := 2^m
  let dense := g4eDensePlan N N tower
  have hb := g6d_base_certificate m (f 0) cert.baseSize cert.baseDepth
  obtain ⟨ha,hq,hmarg,hqpos,hL,hB,hc,hbudget⟩ := hb
  have hbottom : g4cBottom dense=base := g6d_bottom_exact P A m h t f h
  have htop : g4dTopParams tower=g6dParams (f h) := g6d_top_exact P A m h t f h
  have hband : ∀ j, j<h → (plan j).count≤g6cCut m plan j := by
    intro j _
    change g6dCut m j≤g6cCut m (g6dPlan m h t f) j
    rw [g6d_cut_exact]
    exact Nat.le_refl _
  have hT : ∀ j, j<h → g6cCut m plan (j+1)≤(plan j).T+1 := by
    intro j hj
    change g6cCut m (g6dPlan m h t f) (j+1)≤2^t+1
    rw [g6d_cut_exact]
    have hh := Nat.le_trans (g6d_cut_mono m (j+1) h (by omega)) cert.kernel
    omega
  have hnum : ∀ j, j<h → let prior := g6cBuild P A m base plan j
      G6CNumeric (g4dLayerInput (N*N) prior (g6cLayer P A m plan j prior)) (g6cCut m plan j) := by
    intro j hj
    exact g6d_real_input_numeric P A m h t f j hj (cert.steps j hj) (cert.width (j+1) (by omega)) (cert.depth j (by omega))
  have hwindow : time<2*g6cCut m plan h := by
    change time<2*g6cCut m (g6dPlan m h t f) h
    rw [g6d_cut_exact]
    exact cert.window
  have hden : 0<(g4dTopParams tower).den := by
    rw [htop]
    exact positive_nat_power 2 (by decide) _
  have hquarter : 4*(g4dTopParams tower).num≤(g4dTopParams tower).den := by
    rw [htop]
    exact g6c_pow_two_mono 2 _ cert.topError
  have hdepth := g6d_depth_logs m (g6dBeta m h) t h f cert.baseLog cert.steps cert.depthLogStep
  have htotal : g4eTotal 1 q N dense≤(N*N)*2^(g6dSurvExp f h) := g6d_total_bound P A m h t f cert.depth hdepth cert.steps h (Nat.le_refl _)
  have hkeep : g4eKeep 1 q N dense=N*N := by
    rw [g4e_keep_exact,Nat.one_mul]
  have hdegree : (p-1)*(time*(g4dTopParams tower).d)≤2^(pExp+timeExp+(f h).depthExp) := by
    rw [htop]
    calc
      _ ≤ 2^pExp*(2^timeExp*2^(f h).depthExp) := Nat.mul_le_mul cert.primeBound (Nat.mul_le_mul cert.timeBound (hdepth h (Nat.le_refl _)))
      _ = _ := by simp only [← Nat.pow_add,Nat.add_assoc]
  have hboth := g6d_gap_arith N m (g4eTotal 1 q N dense) (N*N) (g6dSurvExp f h)
    (pExp+timeExp+(f h).depthExp) ((p-1)*(time*(g4dTopParams tower).d)) rfl
    (Nat.mul_pos hL hL) htotal hdegree cert.mean cert.gap
  have hH : g4dRealSize (N*N) tower≤(g4dTopParams tower).H := by
    rw [htop]
    have hs := g6d_size_bound P A m base plan h
    have hs' : g4dRealSize (N*N) tower+1≤2^(g6dBeta m h) := by
      change g4dRealSize (N*N) tower+1≤2^(2*g6dCut m h)
      rw [← g6d_cut_exact m h t f h]
      exact hs
    exact Nat.le_trans (by omega : g4dRealSize (N*N) tower≤2^(g6dBeta m h)) (g6c_pow_two_mono _ _ cert.topFamily)
  have hw : 1≤(g4dTopParams tower).w := by rw [htop]; exact positive_nat_power 2 (by decide) _
  obtain ⟨_,_,_,_,_,_,C,hgi,hprefix,_,herr⟩ := g6c_completed_dense_error P hd A 1 q N N time p m i h base plan tower rfl rfl rfl
    hfix hband hT hnum hwindow cert.target ha hq hmarg hqpos hL hB
    (by rw [hbottom]; exact hc) (by rw [hbottom]; simpa only [base,g6dParams,Nat.mul_one,Nat.one_mul] using hbudget) hden hquarter
    (by rw [hkeep]; exact hboth.1) (by rw [hkeep]; exact hboth.2) hH hw hcheck
  exact ⟨C,hgi,hprefix,herr⟩

/-- Density step from any compatible frozen prefix, including the exact
strict boundary convention. This does not assert existence of certificates
for all clocks inside Lean; their existence is the analytic theorem. -/
theorem g6d_prefix_error {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (A : G6BWord → Bool)
    (cut m h t time p i pExp timeExp : Nat) (f : Nat → G6DProfile)
    (hgi : g6cGIThrough P A cut) (hfresh : 2*cut≤2*m+1)
    (cert : G6DCertificate m h t time p pExp timeExp f) (hcheck : g6bFermatCheck p=true) :
    ∃ C : G6BWord → Bool,
      (∀ row, 0<row.length → g6cGIAt P C row) ∧
      (∀ word, word.length<2*cut → C word=A word) ∧
      ¬ ((g6bCount P.step C time (P.initial i (g6cRepeat true m)) % (p : Int) ≠ 0) ↔ g6bStringEmpty m C) := by
  let B := g6cComplete P A cut
  have hb : g6cGIThrough P B (2*m+1) := fun row hr _ => g6c_complete_gi P hd A cut hgi row hr
  obtain ⟨C,hC,hprefix,herr⟩ := g6d_certified_error P hd B m h t time p i pExp timeExp f cert hb hcheck
  refine ⟨C,hC,?_,herr⟩
  intro word hw
  exact (hprefix word (by omega)).trans (g6c_complete_prefix P A cut word hw)



#print axioms g6d_bernoulli
#print axioms g6d_half_power
#print axioms g6d_kappa_even
#print axioms g6d_kappa_dyadic
#print axioms g6d_three_charges
#print axioms g6d_layer_budget
#print axioms g6d_term_bound
#print axioms g6d_family_bound
#print axioms g6d_base_ratio
#print axioms g6d_base_budget_arith
#print axioms g6d_domain_mass
#print axioms g6d_one_length_mass
#print axioms g6d_band_mass
#print axioms g6d_size_bound
#print axioms g6d_input_B_exact
#print axioms g6d_qbase_eq
#print axioms g6d_pow2_scale
#print axioms g6d_budget_powers
#print axioms g6d_input_certificate
#print axioms g6d_base_certificate
#print axioms g6d_cut_exact
#print axioms g6d_cut_mono
#print axioms g6d_top_exact
#print axioms g6d_bottom_exact
#print axioms g6d_real_input_numeric
#print axioms g6d_total_bound
#print axioms g6d_gap_arith
#print axioms g6d_depth_log_step
#print axioms g6d_depth_logs
#print axioms g6d_certified_error
#print axioms g6d_prefix_error

end GlobalSingletonEncoding


/-! G7: constructive simultaneous diagonalization from G6c.
No arbitrary selection of a function-valued separating oracle is needed.
A finite truth table is selected by a Boolean test. Numerical existence
at the explicit input-size schedule remains the precise external premise.
The table search is deliberately not claimed to run in polynomial time. -/
namespace GlobalSingletonEncoding

structure G7Task where
  machine : Nat
  modulus : Nat
  coeff : Nat
  exponent : Nat

def g7Clock (task : G7Task) (m : Nat) : Nat :=
  2*m+1+task.coeff*(m+1)^task.exponent

/-- An intentionally enormous explicit input size. The analytic G6c bound
is satisfied at this choice; the universal numeric existence theorem is
not proved by the present Lean module. Including cut makes freshness
immediate without an additional search or oracle-dependent decision. -/
def g7Size (task : G7Task) (cut : Nat) : Nat :=
  cut+2^(64*(task.coeff+task.exponent+task.modulus+cut+10))

theorem g7_size_fresh (task : G7Task) (cut : Nat) : 2*cut≤2*g7Size task cut+1 := by
  have h : cut≤g7Size task cut := Nat.le_add_right _ _
  omega

theorem g7_size_ge (task : G7Task) (cut : Nat) : cut≤g7Size task cut := by
  exact Nat.le_add_right _ _

theorem g7_clock_target (task : G7Task) (m : Nat) : 2*m+1≤g7Clock task m := by
  unfold g7Clock
  omega

/-- This is the remaining numerical obligation, not a choice function.
Existential profile data are used only inside a proof of finite search
completeness. No elimination of that existential into an oracle occurs. -/
def g7NumericReady : Prop := ∀ task : G7Task, ∀ cut : Nat,
    g6bFermatCheck task.modulus = true →
    ∃ (h t pExp timeExp : Nat) (f : Nat → G6DProfile),
      G6DCertificate (g7Size task cut) h t (g7Clock task (g7Size task cut))
        task.modulus pExp timeExp f

def g7Error {σ : Type} (P : G6CProgram σ) (task : G7Task) (m : Nat) (A : G6BWord → Bool) : Prop :=
  ¬ ((g6bCount P.step A (g7Clock task m) (P.initial task.machine (g6cRepeat true m)) %
      (task.modulus : Int) ≠ 0) ↔ g6bStringEmpty m A)

def g7FullGI {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) : Prop :=
  ∀ row, 0<row.length → g6cGIAt P A row

def g7Agree (cut : Nat) (A B : G6BWord → Bool) : Prop :=
  ∀ q, q.length<2*cut → A q=B q

def g7Words (cut : Nat) : List G6BWord := g6cRows 0 (2*cut)

theorem g7_words_spec (cut : Nat) (q : G6BWord) : q ∈ g7Words cut ↔ q.length<2*cut := by
  unfold g7Words
  rw [g6c_rows_spec,Nat.zero_add]
  exact ⟨fun h => h.2,fun h => ⟨Nat.zero_le _,h⟩⟩

def g7Table (cut : Nat) (bits : List Bool) : G6BWord → Bool :=
  g6bOracle (g7Words cut) (fun _ => false) (fun i => (g6bAt i bits).getD false)

/-- Every oracle has an exact finite table representative on the frozen
window, including the empty word. Values outside that window are unused. -/
theorem g7_table_represents (cut : Nat) (A : G6BWord → Bool) :
    g7Agree cut (g7Table cut ((g7Words cut).map A)) A := by
  intro q hq
  have hm := (g7_words_spec cut q).mpr hq
  obtain ⟨i,hi⟩ := g6b_at_of_mem (g7Words cut) q hm
  have hn : (g7Words cut).Nodup := g6c_rows_nodup 0 (2*cut)
  have he := g6b_oracle_at (g7Words cut) (fun _ => false)
    (fun i => (g6bAt i ((g7Words cut).map A)).getD false) hn i q hi
  change g7Table cut ((g7Words cut).map A) q = _ at he
  rw [he,g6b_at_map A i (g7Words cut) q hi] <;> rfl

theorem g7_table_mem (cut : Nat) (A : G6BWord → Bool) :
    (g7Words cut).map A ∈ finiteWords [false,true] (g7Words cut).length := by
  apply (finiteWords_mem [false,true] (g7Words cut).length ((g7Words cut).map A)).mpr
  refine ⟨by simp only [List.length_map],?_⟩
  intro b _
  cases b <;> simp

/-! All tests are finite Boolean predicates, with exact soundness AND
completeness. In particular the compatibility check is not a test of a
single selected suffix, and the target is the physical empty-row predicate. -/
def g7AgreeCheck (cut : Nat) (A B : G6BWord → Bool) : Bool :=
  (g7Words cut).all (fun q => decide (A q=B q))

theorem g7_agree_check (cut : Nat) (A B : G6BWord → Bool) :
    g7AgreeCheck cut A B=true ↔ g7Agree cut A B := by
  unfold g7AgreeCheck g7Agree
  rw [tc2_all_spec]
  exact ⟨fun h q hq => of_decide_eq_true (h q ((g7_words_spec cut q).mpr hq)),
    fun h q hq => decide_eq_true (h q ((g7_words_spec cut q).mp hq))⟩

def g7RowCheck {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (row : G6BWord) : Bool :=
  (digitAlphabet (2^row.length)).any (fun a =>
    (digitAlphabet (2^row.length)).all (fun v =>
      decide ((A (g6bEvenName row v)=true) ↔ (0<g6cCountCode P A row ∧ v=a))))

theorem g7_row_check {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (row : G6BWord) :
    g7RowCheck P A row=true ↔ g6cGIAt P A row := by
  unfold g7RowCheck g6cGIAt
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a,(digitAlphabet_mem _ a).mp ha,?_⟩
    intro v hv
    exact of_decide_eq_true ((tc2_all_spec _ _).mp h v ((digitAlphabet_mem _ v).mpr hv))
  · rintro ⟨a,ha,h⟩
    refine ⟨a,(digitAlphabet_mem _ a).mpr ha,?_⟩
    apply (tc2_all_spec _ _).mpr
    intro v hv
    exact decide_eq_true (h v ((digitAlphabet_mem _ v).mp hv))

def g7Rows (cut : Nat) : List G6BWord := g6cRows 1 (cut-1)

theorem g7_rows_spec (cut : Nat) (row : G6BWord) :
    row ∈ g7Rows cut ↔ 0<row.length ∧ row.length<cut := by
  unfold g7Rows
  rw [g6c_rows_spec]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by omega,by omega⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by omega,by omega⟩

def g7GICheck {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (cut : Nat) : Bool :=
  (g7Rows cut).all (g7RowCheck P A)

theorem g7_gi_check {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) (cut : Nat) :
    g7GICheck P A cut=true ↔ g6cGIThrough P A cut := by
  unfold g7GICheck g6cGIThrough
  rw [tc2_all_spec]
  constructor
  · intro h row hr hc
    exact (g7_row_check P A row).mp (h row ((g7_rows_spec cut row).mpr ⟨hr,hc⟩))
  · intro h row hr
    obtain ⟨hpos,hcut⟩ := (g7_rows_spec cut row).mp hr
    exact (g7_row_check P A row).mpr (h row hpos hcut)

def g7EmptyCheck (m : Nat) (A : G6BWord → Bool) : Bool :=
  (digitAlphabet (2^m)).any (fun r =>
    (digitAlphabet (2^m)).all (fun a => decide (A (g6bBaseName m (r,a))=false)))

theorem g7_empty_check (m : Nat) (A : G6BWord → Bool) :
    g7EmptyCheck m A=true ↔ g6bStringEmpty m A := by
  unfold g7EmptyCheck g6bStringEmpty
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r,hr,h⟩
    refine ⟨r,(digitAlphabet_mem _ r).mp hr,?_⟩
    intro a ha
    exact of_decide_eq_true ((tc2_all_spec _ _).mp h a ((digitAlphabet_mem _ a).mpr ha))
  · rintro ⟨r,hr,h⟩
    refine ⟨r,(digitAlphabet_mem _ r).mpr hr,?_⟩
    apply (tc2_all_spec _ _).mpr
    intro a ha
    exact decide_eq_true (h a ((digitAlphabet_mem _ a).mp ha))

def g7ErrorCheck {σ : Type} (P : G6CProgram σ) (task : G7Task) (m : Nat) (A : G6BWord → Bool) : Bool :=
  decide ((decide (g6bCount P.step A (g7Clock task m) (P.initial task.machine (g6cRepeat true m)) %
    (task.modulus : Int) ≠ 0) : Bool) ≠ g7EmptyCheck m A)

theorem g7_error_check {σ : Type} (P : G6CProgram σ) (task : G7Task) (m : Nat) (A : G6BWord → Bool) :
    g7ErrorCheck P task m A=true ↔ g7Error P task m A := by
  let count := g6bCount P.step A (g7Clock task m) (P.initial task.machine (g6cRepeat true m))
  let X : Bool := decide (count % (task.modulus : Int) ≠ 0)
  let Y := g7EmptyCheck m A
  have hx : X=true ↔ count % (task.modulus : Int) ≠ 0 := ⟨of_decide_eq_true,decide_eq_true⟩
  have hy : Y=true ↔ g6bStringEmpty m A := g7_empty_check m A
  change decide (X≠Y)=true ↔ ¬ ((count % (task.modulus : Int) ≠ 0) ↔ g6bStringEmpty m A)
  constructor
  · intro h he
    apply (of_decide_eq_true h : X≠Y)
    exact g3b_bool_eq X Y (hx.trans (he.trans hy.symm))
  · intro h
    apply decide_eq_true
    intro he
    apply h
    have hh : X=true ↔ Y=true := by rw [he]
    exact hx.symm.trans (hh.trans hy)

/-- Search a finite list; unlike choosing an arbitrary function from an
existential theorem, this returns actual decidable data. -/
def g7First {α : Type} (test : α → Bool) : List α → Option α
  | [] => none
  | x::xs => if test x then some x else g7First test xs

theorem g7_first_sound {α : Type} (test : α → Bool) : ∀ xs x,
    g7First test xs = some x → x ∈ xs ∧ test x=true
  | [],_,h => by cases h
  | y::ys,x,h => by
    cases he : test y with
    | true =>
      have hh : some y=some x := by simpa only [g7First,he,reduceIte] using h
      have hxy := Option.some.inj hh
      subst x
      exact ⟨List.Mem.head _,he⟩
    | false =>
      have hh : g7First test ys=some x := by simpa only [g7First,he,Bool.false_eq_true,reduceIte] using h
      obtain ⟨hm,ht⟩ := g7_first_sound test ys x hh
      exact ⟨List.mem_cons_of_mem _ hm,ht⟩

theorem g7_first_complete {α : Type} (test : α → Bool) : ∀ xs x,
    x ∈ xs → test x=true → ∃ y, g7First test xs=some y
  | [],_,hm,_ => False.elim (List.not_mem_nil hm)
  | z::zs,x,hm,hx => by
    cases hz : test z with
    | true => exact ⟨z,by simp only [g7First,hz,reduceIte]⟩
    | false =>
      rcases List.mem_cons.mp hm with he | ht
      · subst x; rw [hz] at hx; cases hx
      · obtain ⟨y,hy⟩ := g7_first_complete test zs x ht hx
        exact ⟨y,by simp only [g7First,hz,Bool.false_eq_true,reduceIte,hy]⟩

structure G7State where
  cut : Nat
  oracle : G6BWord → Bool

def g7NewCut (task : G7Task) (oldcut : Nat) : Nat := oldcut+g7Clock task (g7Size task oldcut)+1

theorem g7_newcut_growth (task : G7Task) (cut : Nat) : cut<g7NewCut task cut := by
  unfold g7NewCut
  omega

theorem g7_newcut_window (task : G7Task) (cut : Nat) : g7Clock task (g7Size task cut)<2*g7NewCut task cut := by
  unfold g7NewCut
  omega

def g7CandidateOK {σ : Type} (P : G6CProgram σ) (task : G7Task) (old : G7State) (bits : List Bool) : Prop :=
  let cut := g7NewCut task old.cut
  let A := g7Table cut bits
  g7Agree old.cut old.oracle A ∧ g6cGIThrough P A cut ∧ g7Error P task (g7Size task old.cut) A

def g7CandidateCheck {σ : Type} (P : G6CProgram σ) (task : G7Task) (old : G7State) (bits : List Bool) : Bool :=
  let cut := g7NewCut task old.cut
  let A := g7Table cut bits
  g7AgreeCheck old.cut old.oracle A && (g7GICheck P A cut && g7ErrorCheck P task (g7Size task old.cut) A)

theorem g7_candidate_check {σ : Type} (P : G6CProgram σ) (task : G7Task) (old : G7State) (bits : List Bool) :
    g7CandidateCheck P task old bits=true ↔ g7CandidateOK P task old bits := by
  unfold g7CandidateCheck g7CandidateOK
  simp only [tc2_and_spec,g7_agree_check,g7_gi_check,g7_error_check]

def g7Search {σ : Type} (P : G6CProgram σ) (task : G7Task) (old : G7State) : Option (List Bool) :=
  g7First (g7CandidateCheck P task old) (finiteWords [false,true] (g7Words (g7NewCut task old.cut)).length)

theorem g7_error_transfer {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (task : G7Task)
    (m cut : Nat) (A B : G6BWord → Bool) (hw : g7Clock task m<2*cut)
    (he : g7Agree cut A B) (herr : g7Error P task m A) : g7Error P task m B := by
  have hwin : g6bWindowOK P.step (g7Clock task m) (g7Clock task m) (P.initial task.machine (g6cRepeat true m)) := by
    apply g6c_window P hd
    rw [hd.1,Nat.zero_add]
    exact Nat.le_refl _
  exact g6b_freeze_error P.step A B (g7Clock task m) (g7Clock task m) task.modulus m
    (P.initial task.machine (g6cRepeat true m)) hwin (g7_clock_target task m)
    (fun q hq => he q (by omega)) herr

/-- The verified G6c existential theorem is invoked in Prop only. Its
actual oracle witnesses a FINITE table satisfying the decidable check. -/
theorem g7_search_exists {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (task : G7Task) (old : G7State) (hcheck : g6bFermatCheck task.modulus=true)
    (hgi : g6cGIThrough P old.oracle old.cut) : ∃ bits, g7Search P task old=some bits := by
  let m := g7Size task old.cut
  let cut := g7NewCut task old.cut
  obtain ⟨h,t,pExp,timeExp,f,cert⟩ := ready task old.cut hcheck
  obtain ⟨C,hC,hprefix,herr⟩ := g6d_prefix_error P hd old.oracle old.cut m h t (g7Clock task m)
    task.modulus task.machine pExp timeExp f hgi (g7_size_fresh task old.cut) cert hcheck
  let bits := (g7Words cut).map C
  let A := g7Table cut bits
  have he : g7Agree cut A C := g7_table_represents cut C
  have hgrowth : old.cut<cut := g7_newcut_growth task old.cut
  have hwindow : g7Clock task m<2*cut := g7_newcut_window task old.cut
  have hOK : g7CandidateOK P task old bits := by
    change g7Agree old.cut old.oracle A ∧ g6cGIThrough P A cut ∧ g7Error P task m A
    refine ⟨?_,?_,?_⟩
    · intro q hq
      exact (hprefix q hq).symm.trans (he q (by omega)).symm
    · intro row hr hc
      apply g6c_gi_transfer P hd A C row
      · intro q hq; exact he q (by omega)
      · exact hC row hr
    · exact g7_error_transfer P hd task m cut C A hwindow (fun q hq => (he q hq).symm) herr
  exact g7_first_complete (g7CandidateCheck P task old) _ bits (g7_table_mem cut C)
    ((g7_candidate_check P task old bits).mpr hOK)

def g7Next {σ : Type} (P : G6CProgram σ) (task : G7Task) (old : G7State) : G7State :=
  match g7Search P task old with
  | none => old
  | some bits => ⟨g7NewCut task old.cut,g7Table (g7NewCut task old.cut) bits⟩

/-- In the admitted domain, the fallback branch is unreachable. The
returned data are exactly the finite table checked by g7Search. -/
theorem g7_next_spec {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (task : G7Task) (old : G7State) (hcheck : g6bFermatCheck task.modulus=true)
    (hgi : g6cGIThrough P old.oracle old.cut) :
    let next := g7Next P task old
    next.cut=g7NewCut task old.cut ∧ old.cut<next.cut ∧
      g7Agree old.cut old.oracle next.oracle ∧ g6cGIThrough P next.oracle next.cut ∧
      g7Error P task (g7Size task old.cut) next.oracle := by
  obtain ⟨bits,hbits⟩ := g7_search_exists P hd ready task old hcheck hgi
  have he : g7First (g7CandidateCheck P task old) _=some bits := hbits
  have hc := (g7_first_sound (g7CandidateCheck P task old) _ bits he).2
  have hOK := (g7_candidate_check P task old bits).mp hc
  unfold g7Next
  rw [hbits]
  exact ⟨rfl,g7_newcut_growth task old.cut,hOK.1,hOK.2.1,hOK.2.2⟩

/-! Countable enumeration. Every tuple (i,p,c,e) with a valid residue
certificate appears arbitrarily late. Invalid moduli map to 2; they are
not silently treated as primes. No enumeration of functions is assumed. -/
def g7SafeMod (p : Nat) : Nat := if g6bFermatCheck p then p else 2

theorem g7_safe_mod (p : Nat) : g6bFermatCheck (g7SafeMod p)=true := by
  cases he : g6bFermatCheck p with
  | true => simp only [g7SafeMod,he,reduceIte]
  | false => simp only [g7SafeMod,he,Bool.false_eq_true,reduceIte] <;> decide

def g7TaskOf : List Nat → G7Task
  | [i,p,c,e] => ⟨i,g7SafeMod p,c,e⟩
  | _ => ⟨0,2,1,1⟩

theorem g7_task_valid : ∀ xs : List Nat, g6bFermatCheck (g7TaskOf xs).modulus=true := by
  intro xs
  cases xs with
  | nil => exact (by decide : g6bFermatCheck 2=true)
  | cons i xs =>
    cases xs with
    | nil => exact (by decide : g6bFermatCheck 2=true)
    | cons p xs =>
      cases xs with
      | nil => exact (by decide : g6bFermatCheck 2=true)
      | cons c xs =>
        cases xs with
        | nil => exact (by decide : g6bFermatCheck 2=true)
        | cons e xs =>
          cases xs with
          | nil => exact g7_safe_mod p
          | cons _ _ => exact (by decide : g6bFermatCheck 2=true)

def g7Block (n : Nat) : List (List Nat) := finiteWords (digitAlphabet (n+1)) 4

def g7Blocks : Nat → List (List Nat)
  | 0 => []
  | n+1 => g7Blocks n ++ g7Block n

theorem g7_block_member (n i p c e : Nat) (hi : i≤n) (hp : p≤n) (hc : c≤n) (he : e≤n) :
    [i,p,c,e] ∈ g7Block n := by
  apply (finiteWords_mem (digitAlphabet (n+1)) 4 [i,p,c,e]).mpr
  refine ⟨rfl,?_⟩
  intro x hx
  apply (digitAlphabet_mem (n+1) x).mpr
  rcases List.mem_cons.mp hx with h | h
  · subst x; omega
  · rcases List.mem_cons.mp h with h | h
    · subst x; omega
    · rcases List.mem_cons.mp h with h | h
      · subst x; omega
      · rcases List.mem_cons.mp h with h | h
        · subst x; omega
        · cases h

theorem g7_blocks_length : ∀ n, n≤(g7Blocks n).length
  | 0 => Nat.zero_le _
  | n+1 => by
    have h := g7_blocks_length n
    have hm := g7_block_member n 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have hpos : 0<(g7Block n).length := by
      obtain ⟨i,hi⟩ := g6b_at_of_mem _ _ hm
      have hh := g6b_at_bound i _ _ hi
      omega
    simp only [g7Blocks,List.length_append]
    omega

theorem g7_blocks_at_stable (k n : Nat) (xs : List Nat) (h : g6bAt k (g7Blocks n)=some xs) : ∀ extra,
    g6bAt k (g7Blocks (n+extra))=some xs
  | 0 => h
  | e+1 => g6b_at_append k (g7Blocks (n+e)) (g7Block (n+e)) xs (g7_blocks_at_stable k n xs h e)

def g7Enum (k : Nat) : G7Task := g7TaskOf ((g6bAt k (g7Blocks (k+1))).getD [])

theorem g7_enum_valid (k : Nat) : g6bFermatCheck (g7Enum k).modulus=true := g7_task_valid _

/-- This proof does not require the blocks to be duplicate free. Later
blocks intentionally repeat all earlier tuples, yielding unboundedly
many error inputs, not only one error per machine. -/
theorem g7_enum_covers_after (task : G7Task) (bound : Nat) (hcheck : g6bFermatCheck task.modulus=true) :
    ∃ k, bound≤k ∧ g7Enum k=task := by
  let n := task.machine+task.modulus+task.coeff+task.exponent+bound
  let xs := [task.machine,task.modulus,task.coeff,task.exponent]
  have hm : xs ∈ g7Block n := g7_block_member n _ _ _ _ (by dsimp [n]; omega) (by dsimp [n]; omega)
    (by dsimp [n]; omega) (by dsimp [n]; omega)
  obtain ⟨j,hj⟩ := g6b_at_of_mem _ xs hm
  let k := (g7Blocks n).length+j
  have hlen := g7_blocks_length n
  have hkn : n≤k := by dsimp [k]; omega
  have hbound : bound≤k := by dsimp [n] at hkn; omega
  have hk : g6bAt k (g7Blocks (n+1))=some xs := g6b_at_append_right (g7Blocks n) (g7Block n) j xs hj
  have hstable := g7_blocks_at_stable k (n+1) xs hk (k-n)
  have hadd : n+1+(k-n)=k+1 := by omega
  rw [hadd] at hstable
  refine ⟨k,hbound,?_⟩
  unfold g7Enum
  rw [hstable]
  change G7Task.mk task.machine (g7SafeMod task.modulus) task.coeff task.exponent=task
  have hs : g7SafeMod task.modulus=task.modulus := by simp only [g7SafeMod,hcheck,reduceIte]
  rw [hs] <;> cases task <;> rfl

/-! One actual chain and one pointwise limit. A step is allowed to change
an answer at length 2*old.cut, but never at a smaller length. -/
def g7Chain {σ : Type} (P : G6CProgram σ) (initial : G7State) : Nat → G7State
  | 0 => initial
  | k+1 => g7Next P (g7Enum k) (g7Chain P initial k)

theorem g7_chain_gi {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (initial : G7State) (hgi : g6cGIThrough P initial.oracle initial.cut) : ∀ k,
    g6cGIThrough P (g7Chain P initial k).oracle (g7Chain P initial k).cut
  | 0 => hgi
  | k+1 => (g7_next_spec P hd ready (g7Enum k) (g7Chain P initial k) (g7_enum_valid k)
      (g7_chain_gi P hd ready initial hgi k)).2.2.2.1

theorem g7_chain_step {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (initial : G7State) (hgi : g6cGIThrough P initial.oracle initial.cut) (k : Nat) :
    let old := g7Chain P initial k
    let next := g7Chain P initial (k+1)
    old.cut<next.cut ∧ g7Agree old.cut old.oracle next.oracle ∧
      g7Error P (g7Enum k) (g7Size (g7Enum k) old.cut) next.oracle := by
  have h := g7_next_spec P hd ready (g7Enum k) (g7Chain P initial k) (g7_enum_valid k)
    (g7_chain_gi P hd ready initial hgi k)
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.2⟩

theorem g7_chain_growth {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (initial : G7State) (hgi : g6cGIThrough P initial.oracle initial.cut) : ∀ k,
    initial.cut+k≤(g7Chain P initial k).cut
  | 0 => Nat.le_refl _
  | k+1 => by
    have h := g7_chain_growth P hd ready initial hgi k
    have hs : (g7Chain P initial k).cut < (g7Chain P initial (k+1)).cut :=
      (g7_chain_step P hd ready initial hgi k).1
    omega

theorem g7_chain_cut_mono {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (initial : G7State) (hgi : g6cGIThrough P initial.oracle initial.cut) (k : Nat) : ∀ e,
    (g7Chain P initial k).cut≤(g7Chain P initial (k+e)).cut
  | 0 => Nat.le_refl _
  | e+1 => by
    have h := g7_chain_cut_mono P hd ready initial hgi k e
    have hs := (g7_chain_step P hd ready initial hgi (k+e)).1
    exact Nat.le_trans h (Nat.le_of_lt hs)

theorem g7_chain_agree {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (initial : G7State) (hgi : g6cGIThrough P initial.oracle initial.cut) (k : Nat) : ∀ e,
    g7Agree (g7Chain P initial k).cut (g7Chain P initial k).oracle (g7Chain P initial (k+e)).oracle
  | 0 => fun _ _ => rfl
  | e+1 => by
    intro q hq
    have hc := g7_chain_cut_mono P hd ready initial hgi k e
    have hh := g7_chain_agree P hd ready initial hgi k e q hq
    have hs := (g7_chain_step P hd ready initial hgi (k+e)).2.1 q (by omega)
    exact hh.trans hs

def g7Limit {σ : Type} (P : G6CProgram σ) (initial : G7State) : G6BWord → Bool :=
  fun q => (g7Chain P initial (q.length+1)).oracle q

/-- The pointwise limit is actually a finite-stage lookup for each word.
Once frozen, a word has exactly that value in the limit. -/
theorem g7_limit_agree {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (initial : G7State) (hgi : g6cGIThrough P initial.oracle initial.cut) (k : Nat) :
    g7Agree (g7Chain P initial k).cut (g7Chain P initial k).oracle (g7Limit P initial) := by
  intro q hq
  unfold g7Limit
  by_cases he : k≤q.length+1
  · have hadd : k+(q.length+1-k)=q.length+1 := by omega
    have h := g7_chain_agree P hd ready initial hgi k (q.length+1-k) q hq
    rw [hadd] at h
    exact h
  · have hadd : q.length+1+(k-(q.length+1))=k := by omega
    have hg := g7_chain_growth P hd ready initial hgi (q.length+1)
    have h := g7_chain_agree P hd ready initial hgi (q.length+1) (k-(q.length+1)) q (by omega)
    rw [hadd] at h
    exact h.symm

theorem g7_limit_gi {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (initial : G7State) (hgi : g6cGIThrough P initial.oracle initial.cut) : g7FullGI P (g7Limit P initial) := by
  intro row hr
  let k := row.length+1
  have hg := g7_chain_growth P hd ready initial hgi k
  have hrow : row.length<(g7Chain P initial k).cut := by dsimp [k] at hg ⊢; omega
  apply g6c_gi_transfer P hd (g7Limit P initial) (g7Chain P initial k).oracle row
  · intro q hq
    exact (g7_limit_agree P hd ready initial hgi k q (by omega)).symm
  · exact g7_chain_gi P hd ready initial hgi k row hr hrow

theorem g7_limit_error {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (initial : G7State) (hgi : g6cGIThrough P initial.oracle initial.cut) (k : Nat) :
    g7Error P (g7Enum k) (g7Size (g7Enum k) (g7Chain P initial k).cut) (g7Limit P initial) := by
  let old := g7Chain P initial k
  let next := g7Chain P initial (k+1)
  let task := g7Enum k
  have hn := g7_next_spec P hd ready task old (g7_enum_valid k) (g7_chain_gi P hd ready initial hgi k)
  have he : next.cut=g7NewCut task old.cut := hn.1
  have hw : g7Clock task (g7Size task old.cut)<2*next.cut := by rw [he]; exact g7_newcut_window task old.cut
  exact g7_error_transfer P hd task (g7Size task old.cut) next.cut next.oracle (g7Limit P initial) hw
    (g7_limit_agree P hd ready initial hgi (k+1)) hn.2.2.2.2

/-- Simultaneous separation on the same total oracle, with arbitrarily
large error inputs for every enumerated clock envelope. -/
theorem g7_limit_all_errors {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (initial : G7State) (hgi : g6cGIThrough P initial.oracle initial.cut) :
    ∀ task : G7Task, g6bFermatCheck task.modulus=true → ∀ bound,
      ∃ m, bound≤m ∧ g7Error P task m (g7Limit P initial) := by
  intro task ht bound
  obtain ⟨k,hk,he⟩ := g7_enum_covers_after task bound ht
  let m := g7Size (g7Enum k) (g7Chain P initial k).cut
  have hs := g7_size_ge (g7Enum k) (g7Chain P initial k).cut
  have hg := g7_chain_growth P hd ready initial hgi k
  refine ⟨m,by change bound≤g7Size (g7Enum k) (g7Chain P initial k).cut; omega,?_⟩
  have h := g7_limit_error P hd ready initial hgi k
  change g7Error P task m (g7Limit P initial)
  rw [← he]
  exact h

/-- The prefix-density assertion directly implies existence from cut zero.
This is not a formal theorem about Baire category or standard complexity
class encodings: it states the exact diagonal property in the operational
model, conditional only on its original discipline and numeric readiness. -/
theorem g7_simultaneous_prefix {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (A : G6BWord → Bool) (cut : Nat) (hgi : g6cGIThrough P A cut) :
    ∃ C : G6BWord → Bool, g7FullGI P C ∧ g7Agree cut A C ∧
      (∀ task : G7Task, g6bFermatCheck task.modulus=true → ∀ bound,
        ∃ m, bound≤m ∧ g7Error P task m C) := by
  let initial : G7State := ⟨cut,A⟩
  exact ⟨g7Limit P initial,g7_limit_gi P hd ready initial hgi,
    g7_limit_agree P hd ready initial hgi 0,g7_limit_all_errors P hd ready initial hgi⟩

theorem g7_simultaneous_exists {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady) :
    ∃ C : G6BWord → Bool, g7FullGI P C ∧
      (∀ task : G7Task, g6bFermatCheck task.modulus=true → ∀ bound,
        ∃ m, bound≤m ∧ g7Error P task m C) := by
  obtain ⟨C,hg,_,he⟩ := g7_simultaneous_prefix P hd ready (fun _ => false) 0
    (fun row _ h => False.elim (Nat.not_lt_zero row.length h))
  exact ⟨C,hg,he⟩


/-- The exact separating set is a countable intersection of predicates
whose membership is witnessed by a finite window. The topology itself
is intentionally not encoded in this zero-import module. -/
def g7Separates {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) : Prop :=
  ∀ task : G7Task, g6bFermatCheck task.modulus=true → ∃ m, g7Error P task m A

theorem g7_countable_intersection {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool) :
    g7Separates P A ↔ ∀ k, ∃ m, g7Error P (g7Enum k) m A := by
  constructor
  · intro h k
    exact h (g7Enum k) (g7_enum_valid k)
  · intro h task ht
    obtain ⟨k,_,hk⟩ := g7_enum_covers_after task 0 ht
    obtain ⟨m,hm⟩ := h k
    exact ⟨m,by rw [← hk]; exact hm⟩

theorem g7_error_finite_window {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (task : G7Task) (A : G6BWord → Bool) (m : Nat) (herr : g7Error P task m A) :
    ∃ cut, ∀ B, g7Agree cut A B → g7Error P task m B := by
  refine ⟨g7Clock task m+1,?_⟩
  intro B h
  exact g7_error_transfer P hd task m (g7Clock task m+1) A B (by omega) h herr

theorem g7_dense_separating_set {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) (ready : g7NumericReady)
    (A : G6BWord → Bool) (cut : Nat) (hgi : g6cGIThrough P A cut) :
    ∃ C : G6BWord → Bool, g7FullGI P C ∧ g7Agree cut A C ∧ g7Separates P C := by
  obtain ⟨C,hC,he,herr⟩ := g7_simultaneous_prefix P hd ready A cut hgi
  refine ⟨C,hC,he,?_⟩
  intro task ht
  obtain ⟨m,_,hm⟩ := herr task ht 0
  exact ⟨m,hm⟩


#print axioms g7_size_fresh
#print axioms g7_size_ge
#print axioms g7_clock_target
#print axioms g7_words_spec
#print axioms g7_table_represents
#print axioms g7_table_mem
#print axioms g7_agree_check
#print axioms g7_row_check
#print axioms g7_rows_spec
#print axioms g7_gi_check
#print axioms g7_empty_check
#print axioms g7_error_check
#print axioms g7_first_sound
#print axioms g7_first_complete
#print axioms g7_newcut_growth
#print axioms g7_newcut_window
#print axioms g7_candidate_check
#print axioms g7_error_transfer
#print axioms g7_search_exists
#print axioms g7_next_spec
#print axioms g7_safe_mod
#print axioms g7_task_valid
#print axioms g7_block_member
#print axioms g7_blocks_length
#print axioms g7_blocks_at_stable
#print axioms g7_enum_valid
#print axioms g7_enum_covers_after
#print axioms g7_chain_gi
#print axioms g7_chain_step
#print axioms g7_chain_growth
#print axioms g7_chain_cut_mono
#print axioms g7_chain_agree
#print axioms g7_limit_agree
#print axioms g7_limit_gi
#print axioms g7_limit_error
#print axioms g7_limit_all_errors
#print axioms g7_simultaneous_prefix
#print axioms g7_simultaneous_exists
#print axioms g7_countable_intersection
#print axioms g7_error_finite_window
#print axioms g7_dense_separating_set

end GlobalSingletonEncoding


/-! G8. Uniform construction of the exact G6DCertificate required by G7.
The number of layers is deliberately much larger than necessary. We use
powers of a single scale A to bound all exponent recurrences, with ample
slack. No change to the historical definitions or numerical contract. -/
namespace GlobalSingletonEncoding

theorem g8_succ_le_pow : ∀ n : Nat, n+1≤2^n
  | 0 => by decide
  | n+1 => by
    have h := g8_succ_le_pow n
    rw [Nat.pow_succ]
    omega

theorem g8_pow_mono (A : Nat) (ha : 0<A) (i j : Nat) (h : i≤j) : A^i≤A^j := by
  have he : j=i+(j-i) := by omega
  have hp : 1≤A^(j-i) := positive_nat_power A ha _
  calc
    A^i = A^i*1 := (Nat.mul_one _).symm
    _ ≤ A^i*A^(j-i) := Nat.mul_le_mul_left _ hp
    _ = A^j := by rw [← Nat.pow_add,← he]

theorem g8_mul_bound (A i j x y : Nat) (hx : x≤A^i) (hy : y≤A^j) : x*y≤A^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hx hy

theorem g8_sum4 (A n x y z w : Nat) (ha : 4≤A)
    (hx : x≤A^n) (hy : y≤A^n) (hz : z≤A^n) (hw : w≤A^n) :
    x+y+z+w≤A^(n+1) := by
  calc
    _ ≤ 4*A^n := by omega
    _ ≤ A^n*A := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (A^n) ha
    _ = _ := (Nat.pow_succ _ _).symm

theorem g8_pow2_sum (n x y : Nat) (hx : x≤2^n) (hy : y≤2^n) : x+y≤2^(n+1) := by
  rw [Nat.pow_succ]; omega

/-! Schedule: h=A^4, t=A^5, where A=2^Y. No minimal-height search. -/
def g8Y (task : G7Task) (cut : Nat) : Nat := task.coeff+task.exponent+task.modulus+cut+10
def g8Scale (task : G7Task) (cut : Nat) : Nat := 2^(g8Y task cut)

theorem g8_schedule (task : G7Task) (cut : Nat) :
    let Y := g8Y task cut
    let A := g8Scale task cut
    let m := g7Size task cut
    let h := A^4
    let t := A^5
    128≤A ∧ A^64≤m ∧ 2≤m ∧ g7Clock task m≤2^h ∧
      g7Clock task m<2*g6dCut m h ∧ g6dCut m h≤2^t ∧
      task.modulus-1≤2^Y := by
  let Y := g8Y task cut
  let A := g8Scale task cut
  let m := g7Size task cut
  let h := A^4
  let t := A^5
  let x := 64*Y+2
  have hY : 10≤Y := by unfold Y g8Y; omega
  have hcut : cut+1≤Y := by unfold Y g8Y; omega
  have hcoeff : task.coeff≤Y := by unfold Y g8Y; omega
  have hexp : task.exponent≤Y := by unfold Y g8Y; omega
  have hp : task.modulus-1≤Y := by unfold Y g8Y; omega
  have ha : 128≤A := g6c_pow_two_mono 7 Y (by omega)
  have hap : 0<A := by omega
  have hy : Y≤A := by have hh := g8_succ_le_pow Y; change Y+1≤A at hh; omega
  have hmEq : m=cut+2^(64*Y) := rfl
  have h64 : A^64=2^(64*Y) := (bt_pow_blocks 2 Y 64).symm
  have hlarge : A^64≤m := by rw [h64,hmEq]; omega
  have hm : 2≤m := Nat.le_trans (by change 2≤2^(64*Y); exact g6c_pow_two_mono 1 _ (by omega)) (by rw [hmEq]; omega)
  have hpre : cut+1≤2^(64*Y) := Nat.le_trans (by omega : cut+1≤A) (g6c_pow_two_mono Y _ (by omega))
  have hm1 : m+1≤2^(64*Y+1) := by rw [hmEq,Nat.pow_succ]; omega
  have hn : 2*m+1≤2^x := by change 2*m+1≤2^(64*Y+2); rw [show 64*Y+2=(64*Y+1)+1 by omega,Nat.pow_succ]; omega
  have hmx : m+1≤2^x := by omega
  have hx : x≤A^2 := by
    have hh := Nat.mul_le_mul_right A (show 66≤A by omega)
    rw [Nat.pow_succ,Nat.pow_one]
    change 64*Y+2≤A*A
    omega
  have hWexp : Y+x*task.exponent+x+1≤h := by
    change Y+x*task.exponent+x+1≤A^4
    have hA3 : A≤A^3 := by simpa only [Nat.pow_one] using g8_pow_mono A hap 1 3 (by decide)
    have hA23 := g8_pow_mono A hap 2 3 (by decide)
    have hxe : x*task.exponent≤A^3 := g8_mul_bound A 2 1 x task.exponent hx (by rw [Nat.pow_one]; omega)
    exact g8_sum4 A 3 Y (x*task.exponent) x 1 (by omega) (Nat.le_trans hy hA3) hxe (Nat.le_trans hx hA23) (positive_nat_power A hap 3)
  have hpoly : task.coeff*(m+1)^task.exponent≤2^(Y+x*task.exponent) := by
    rw [Nat.pow_add, Nat.mul_comm x task.exponent, bt_pow_blocks 2 x task.exponent]
    exact Nat.mul_le_mul (Nat.le_trans hcoeff hy) (tc_pow_mono _ _ hmx _)
  have hW : g7Clock task m≤2^h := by
    unfold g7Clock
    apply Nat.le_trans (g8_pow2_sum (Y+x*task.exponent+x) _ _
      (Nat.le_trans hn (g6c_pow_two_mono _ _ (by omega)))
      (Nat.le_trans hpoly (g6c_pow_two_mono _ _ (by omega))))
    exact g6c_pow_two_mono _ _ hWexp
  have hx_h : x+h≤t := by
    change x+A^4≤A^5
    have hh := Nat.le_trans hx (g8_pow_mono A hap 2 4 (by decide))
    exact g8_sum4 A 4 x (A^4) 0 0 (by omega) hh (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _)
  have hkernel : g6dCut m h≤2^t := by
    unfold g6dCut
    calc
      _ ≤ 2^x*2^h := Nat.mul_le_mul_right _ hn
      _ = 2^(x+h) := g6d_pow2_scale _ _
      _ ≤ _ := g6c_pow_two_mono _ _ hx_h
  have hwin : g7Clock task m<2*g6dCut m h := by
    have ht : 2^h≤g6dCut m h := by
      unfold g6dCut
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^h) (show 1≤2*m+1 by omega)
    have hz := positive_nat_power 2 (by decide) h
    omega
  exact ⟨ha,hlarge,hm,hW,hwin,hkernel,by change task.modulus-1≤A; omega⟩

/-! Backward profile, followed by forward actual depths. -/
def g8BackStep (beta t : Nat) (z : G6DProfile) : G6DProfile :=
  ⟨z.familyExp+(beta+2)*((2^z.widthExp+1)*g6dRounds z+2^z.widthExp)+2,
   z.widthExp+t,z.errorExp+2+(3+z.widthExp)*g6dRounds z,0,0,0,0⟩

def g8Back (beta t : Nat) : Nat → G6DProfile
  | 0 => ⟨beta,1,2,0,0,0,0⟩
  | k+1 => g8BackStep beta t (g8Back beta t k)

def g8Depth (beta t h : Nat) : Nat → Nat
  | 0 => g6dRounds (g8Back beta t h)+4
  | j+1 => let z := g8Back beta t (h-(j+1))
    g6dRounds z*(g6dFactor beta z*g8Depth beta t h j)

def g8Profile (beta t h R : Nat) (j : Nat) : G6DProfile :=
  let z := g8Back beta t (h-j)
  ⟨z.familyExp,z.widthExp,z.errorExp,g8Depth beta t h j,(j+1)*(2*R),R,R⟩

theorem g8_back_width (beta t : Nat) : ∀ k, (g8Back beta t k).widthExp=1+k*t
  | 0 => by simp [g8Back]
  | k+1 => by simp only [g8Back,g8BackStep,g8_back_width beta t k,Nat.succ_mul]; omega

theorem g8_back_rounds_pos (beta t k : Nat) : 1≤g6dRounds (g8Back beta t k) := by unfold g6dRounds; omega

theorem g8_factor_pos (beta : Nat) (z : G6DProfile) : 0<g6dFactor beta z := by
  unfold g6dFactor
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _)

theorem g8_depth_pos (beta t h : Nat) : ∀ j, 0<g8Depth beta t h j
  | 0 => by change 0<g6dRounds (g8Back beta t h)+4; omega
  | j+1 => Nat.mul_pos (g8_back_rounds_pos beta t _) (Nat.mul_pos (g8_factor_pos beta _) (g8_depth_pos beta t h j))

theorem g8_rounds_step (beta t : Nat) (z : G6DProfile) :
    g6dRounds (g8BackStep beta t z) = g6dRounds z +
      ((beta+2)*(2^z.widthExp+1))*g6dRounds z+(beta+2)*2^z.widthExp+
      (3+z.widthExp)*g6dRounds z+4 := by
  let S := g6dRounds z
  let w := 2^z.widthExp
  change (z.familyExp+(beta+2)*((w+1)*S+w)+2)+(z.errorExp+2+(3+z.widthExp)*S)+2 = S+((beta+2)*(w+1))*S+(beta+2)*w+(3+z.widthExp)*S+4
  rw [Nat.mul_add,← Nat.mul_assoc]
  have hs : S=z.familyExp+z.errorExp+2 := rfl
  omega

/-- A single exponent cap controls the multiplier and the factor. -/
theorem g8_round_factor_bound (beta t U L : Nat) (z : G6DProfile)
    (hb : beta+4≤2^(t+3)) (hu : z.widthExp≤U) (hL : t+U+7≤L) :
    g6dRounds (g8BackStep beta t z)≤2^L*g6dRounds z ∧ g6dFactor beta z≤2^L := by
  let S := g6dRounds z
  let w := 2^z.widthExp
  let K := 2^(t+U+4)
  have hs : 1≤S := by unfold S g6dRounds; omega
  have hkp : 1≤K := positive_nat_power 2 (by decide) _
  have hw : w≤2^U := g6c_pow_two_mono _ _ hu
  have hw1 : w+1≤2^(U+1) := g8_pow2_sum U w 1 hw (positive_nat_power 2 (by decide) U)
  have hcoef : (beta+2)*(w+1)≤K := by
    calc
      _ ≤ 2^(t+3)*2^(U+1) := Nat.mul_le_mul (by omega) hw1
      _ = K := by unfold K; rw [g6d_pow2_scale]; congr 1; omega
  have hbw : (beta+2)*w≤K := Nat.le_trans (Nat.mul_le_mul_left _ (by omega : w≤w+1)) hcoef
  have hu3 : 3+z.widthExp≤K := by
    have he := g8_succ_le_pow (z.widthExp+2)
    exact Nat.le_trans (by omega : 3+z.widthExp≤2^(z.widthExp+2)) (g6c_pow_two_mono _ _ (by omega))
  have hKS : 1≤K*S := Nat.mul_pos hkp hs
  have hS : S≤K*S := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right S hkp
  have hK : K≤K*S := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hs
  have h1 := Nat.mul_le_mul_right S hcoef
  have h2 := Nat.mul_le_mul_right S hu3
  have hcap : 8*K≤2^L := by
    calc
      _ = 2^(t+U+7) := by unfold K; rw [show (8:Nat)=2^3 by decide,g6d_pow2_scale]; congr 1; omega
      _ ≤ _ := g6c_pow_two_mono _ _ hL
  constructor
  · rw [g8_rounds_step]
    change S+((beta+2)*(w+1))*S+(beta+2)*w+(3+z.widthExp)*S+4≤2^L*S
    calc
      _ ≤ 8*(K*S) := by omega
      _ = (8*K)*S := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ hcap
  · have hwK : w≤K := Nat.le_trans hw (g6c_pow_two_mono _ _ (by omega))
    have hf : g6dFactor beta z=(beta+2)*w+1+w := rfl
    rw [hf]
    omega

theorem g8_back_bound (beta t U L h : Nat) (hb : beta+4≤2^(t+3))
    (hu : 1+h*t≤U) (hL : t+U+7≤L) : ∀ k, k≤h →
      g6dRounds (g8Back beta t k)≤2^(L*(k+1)) := by
  intro k
  induction k with
  | zero =>
    intro _
    change beta+2+2≤2^(L*1)
    rw [Nat.mul_one]
    exact Nat.le_trans (by omega : beta+2+2≤2^(t+3)) (g6c_pow_two_mono _ _ (by omega))
  | succ k ih =>
    intro hk
    have hw : (g8Back beta t k).widthExp≤U := by
      rw [g8_back_width]
      have hh := Nat.mul_le_mul_right t (show k≤h by omega)
      omega
    have hs := (g8_round_factor_bound beta t U L (g8Back beta t k) hb hw hL).1
    change g6dRounds (g8BackStep beta t (g8Back beta t k))≤2^(L*(k+1+1))
    calc
      _ ≤ 2^L*g6dRounds (g8Back beta t k) := hs
      _ ≤ 2^L*2^(L*(k+1)) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by
        rw [g6d_pow2_scale]
        congr 1
        rw [Nat.mul_succ L (k+1)]
        omega

theorem g8_profile_width (beta t h R j : Nat) : (g8Profile beta t h R j).widthExp=1+(h-j)*t :=
  g8_back_width beta t (h-j)

theorem g8_profile_rounds (beta t h R j : Nat) :
    g6dRounds (g8Profile beta t h R j)=g6dRounds (g8Back beta t (h-j)) := rfl

theorem g8_profile_factor (beta t h R j : Nat) :
    g6dFactor beta (g8Profile beta t h R j)=g6dFactor beta (g8Back beta t (h-j)) := rfl

theorem g8_profile_step (m beta t h R U L : Nat)
    (hb : beta+4≤2^(t+3)) (hu : 1+h*t≤U) (hL : t+U+7≤L)
    (hR : L*(h+1)≤R) (hm1 : 1+R+U≤m) (hm2 : 6+2*U≤m)
    (j : Nat) (hj : j<h) : G6DStep m beta t (g8Profile beta t h R j) (g8Profile beta t h R (j+1)) := by
  let lo := g8Profile beta t h R j
  let hi := g8Profile beta t h R (j+1)
  let k := h-(j+1)
  have he : h-j=k+1 := by unfold k; omega
  have hk : k≤h := by unfold k; omega
  have hw : (g8Back beta t k).widthExp≤U := by
    rw [g8_back_width]
    have hh := Nat.mul_le_mul_right t hk
    omega
  have hR' : L≤R := by
    have hh := Nat.mul_le_mul_left L (show 1≤h+1 by omega)
    rw [Nat.mul_one] at hh
    exact Nat.le_trans hh hR
  have hround : g6dRounds hi≤2^R := by
    change g6dRounds (g8Profile beta t h R (j+1))≤2^R
    rw [g8_profile_rounds]
    exact Nat.le_trans (g8_back_bound beta t U L h hb hu hL k hk)
      (g6c_pow_two_mono _ _ (Nat.le_trans (Nat.mul_le_mul_left L (by omega : k+1≤h+1)) hR))
  have hfactor : g6dFactor beta hi≤2^R := by
    change g6dFactor beta (g8Profile beta t h R (j+1))≤2^R
    rw [g8_profile_factor]
    exact Nat.le_trans (g8_round_factor_bound beta t U L (g8Back beta t k) hb hw hL).2 (g6c_pow_two_mono _ _ hR')
  change G6DStep m beta t lo hi
  refine {
    family := ?_
    width := ?_
    error := ?_
    depth := ?_
    roundBound := hround
    factorBound := hfactor
    marker := ?_
    kappa := ?_ }
  · unfold lo hi g8Profile; rw [he] <;> rfl
  · unfold lo hi g8Profile; rw [he] <;> rfl
  · unfold lo hi g8Profile; rw [he] <;> rfl
  · rfl
  · change 1+R+(g8Back beta t k).widthExp≤m; omega
  · change 6+2*(g8Back beta t k).widthExp≤m; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hw) 6) hm2

/-- Bound the survival exponent by a sum of upper bounds. -/
theorem g8_survival_bound (f : Nat → G6DProfile) (U R V h : Nat)
    (hu : (f 0).widthExp≤U) (hr : ∀ j, j≤h → (f j).factorExp≤R)
    (hv : ∀ j, j≤h → (f j).depthExp≤V) : ∀ j, j≤h →
    g6dSurvExp f j≤5+2*U+j*(2+R+V) := by
  intro j
  induction j with
  | zero => intro _; simp only [g6dSurvExp,Nat.zero_mul,Nat.add_zero]; omega
  | succ j ih =>
    intro hj
    have hi := ih (by omega)
    have hh := hr (j+1) hj
    have hh' := hv j (by omega)
    simp only [g6dSurvExp,Nat.succ_mul]
    omega

/-- A deliberately generous envelope. All comparisons are of exponents,
not of materialized answer tables. -/
theorem g8_certificate (A m time p pExp : Nat) (ha : 128≤A) (hm : 2≤m)
    (hlarge : A^64≤m) (htarget : 2*m+1≤time) (hwindow : time<2*g6dCut m (A^4))
    (hkernel : g6dCut m (A^4)≤2^(A^5)) (htime : time≤2^(A^4))
    (hp : p-1≤2^pExp) (hpExp : pExp≤A) :
    G6DCertificate m (A^4) (A^5) time p pExp (A^4)
      (g8Profile (g6dBeta m (A^4)) (A^5) (A^4) (A^19)) := by
  let h := A^4
  let t := A^5
  let U := A^10
  let L := A^13
  let R := A^19
  let V := A^26
  let beta := g6dBeta m h
  let f := g8Profile beta t h R
  have ha4 : 4≤A := by omega
  have hap : 0<A := by omega
  have hmono : ∀ i j, i≤j → A^i≤A^j := fun i j hij => g8_pow_mono A hap i j hij
  have hsmall : ∀ n, 1≤n → A≤A^n := by
    intro n hn; simpa only [Nat.pow_one] using hmono 1 n hn
  have hu : 1+h*t≤U := by
    have he : h*t=A^9 := by unfold h t; rw [← Nat.pow_add] <;> rfl
    rw [he]
    exact g8_sum4 A 9 1 (A^9) 0 0 ha4 (positive_nat_power A hap _) (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _)
  have hL : t+U+7≤L := by
    have hh := g8_sum4 A 10 t U 7 0 ha4 (hmono 5 10 (by decide)) (Nat.le_refl _)
      (Nat.le_trans (by omega : 7≤A) (hsmall 10 (by decide))) (Nat.zero_le _)
    exact Nat.le_trans (by simpa only [Nat.add_zero] using hh) (hmono 11 13 (by decide))
  have hR : L*(h+1)≤R := by
    have hh : h+1≤A^5 := g8_sum4 A 4 h 1 0 0 ha4 (Nat.le_refl _) (positive_nat_power A hap _) (Nat.zero_le _) (Nat.zero_le _)
    exact Nat.le_trans (g8_mul_bound A 13 5 L (h+1) (Nat.le_refl _) hh) (hmono 18 19 (by decide))
  have hb : beta+4≤2^(t+3) := by
    have ht : 2≤t := Nat.le_trans (by omega : 2≤A) (hsmall 5 (by decide))
    have h2 : beta≤2^(t+1) := by
      unfold beta g6dBeta
      rw [Nat.pow_succ]
      have hh := Nat.mul_le_mul_left 2 hkernel
      change 2*g6dCut m h≤2*2^t at hh
      omega
    rw [show t+3=(t+1)+2 by omega,Nat.pow_add]
    change beta+4≤2^(t+1)*4
    have h4' : 4≤2^(t+1) := g6c_pow_two_mono 2 _ (by omega)
    omega
  have hm1 : 1+R+U≤m := by
    have hh := g8_sum4 A 19 1 R U 0 ha4 (positive_nat_power A hap _) (Nat.le_refl _) (hmono 10 19 (by decide)) (Nat.zero_le _)
    exact Nat.le_trans (by simpa only [Nat.add_zero] using hh) (Nat.le_trans (hmono 20 64 (by decide)) hlarge)
  have hm2 : 6+2*U≤m := by
    have hh := g8_sum4 A 10 6 U U 0 ha4 (Nat.le_trans (by omega : 6≤A) (hsmall 10 (by decide))) (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _)
    change 6+U+U+0≤A^11 at hh
    exact Nat.le_trans (by omega : 6+2*U≤A^11) (Nat.le_trans (hmono 11 64 (by decide)) hlarge)
  have hV : ∀ j, j≤h → (f j).depthExp≤V := by
    intro j hj
    change (j+1)*(2*R)≤V
    have hj' : j+1≤A^5 := by
      have hh := g8_sum4 A 4 h 1 0 0 ha4 (Nat.le_refl _) (positive_nat_power A hap _) (Nat.zero_le _) (Nat.zero_le _)
      change h+1+0+0≤A^5 at hh
      omega
    have h2 : 2*R≤A^20 := by
      have hh := g8_sum4 A 19 R R 0 0 ha4 (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _)
      change R+R+0+0≤A^20 at hh
      omega
    exact Nat.le_trans (g8_mul_bound A 5 20 (j+1) (2*R) hj' h2) (hmono 25 26 (by decide))
  have hbase : (f 0).depth≤2^(f 0).depthExp := by
    have hs := g8_back_bound beta t U L h hb hu hL h (Nat.le_refl _)
    have hh := Nat.le_trans hs (g6c_pow_two_mono _ _ hR)
    have hRp : 2≤R := Nat.le_trans (by omega : 2≤A) (hsmall 19 (by decide))
    have h4 : 4≤2^R := g6c_pow_two_mono 2 _ hRp
    change g6dRounds (g8Back beta t h)+4≤2^(1*(2*R))
    rw [Nat.one_mul]
    exact Nat.le_trans (g8_pow2_sum R _ _ hh h4) (g6c_pow_two_mono _ _ (by omega))
  have hwidth0 : (f 0).widthExp≤U := by
    change (g8Profile beta t h R 0).widthExp≤U
    rw [g8_profile_width,Nat.sub_zero]; exact hu
  have hs := g8_survival_bound f U R V h hwidth0 (fun _ _ => Nat.le_refl _) hV h (Nat.le_refl _)
  have hsum : 2+R+V≤A^27 := by
    have hh := g8_sum4 A 26 2 R V 0 ha4 (Nat.le_trans (by omega : 2≤A) (hsmall 26 (by decide)))
      (hmono 19 26 (by decide)) (Nat.le_refl _) (Nat.zero_le _)
    simpa only [Nat.add_zero] using hh
  have hprod : h*(2+R+V)≤A^31 := g8_mul_bound A 4 27 h _ (Nat.le_refl _) hsum
  have hS : g6dSurvExp f h≤A^32 := by
    have hh := g8_sum4 A 31 5 U U (h*(2+R+V)) ha4
      (Nat.le_trans (by omega : 5≤A) (hsmall 31 (by decide))) (hmono 10 31 (by decide)) (hmono 10 31 (by decide)) hprod
    change 5+U+U+h*(2+R+V)≤A^32 at hh
    omega
  have hG : pExp+h+(f h).depthExp+2≤A^27 :=
    g8_sum4 A 26 pExp h (f h).depthExp 2 ha4 (Nat.le_trans hpExp (hsmall 26 (by decide)))
      (hmono 4 26 (by decide)) (hV h (Nat.le_refl _)) (Nat.le_trans (by omega : 2≤A) (hsmall 26 (by decide)))
  have hmean : g6dSurvExp f h+5≤m := by
    have hh := g8_sum4 A 32 (g6dSurvExp f h) 5 0 0 ha4 hS
      (Nat.le_trans (by omega : 5≤A) (hsmall 32 (by decide))) (Nat.zero_le _) (Nat.zero_le _)
    change g6dSurvExp f h+5+0+0≤A^33 at hh
    exact Nat.le_trans (by omega : g6dSurvExp f h+5≤A^33) (Nat.le_trans (hmono 33 64 (by decide)) hlarge)
  have hgap : g6dSurvExp f h+(pExp+h+(f h).depthExp)+2≤m := by
    have hh := g8_sum4 A 32 (g6dSurvExp f h) (pExp+h+(f h).depthExp+2) 0 0 ha4 hS
      (Nat.le_trans hG (hmono 27 32 (by decide))) (Nat.zero_le _) (Nat.zero_le _)
    change g6dSurvExp f h+(pExp+h+(f h).depthExp+2)+0+0≤A^33 at hh
    exact Nat.le_trans (by omega : g6dSurvExp f h+(pExp+h+(f h).depthExp)+2≤A^33) (Nat.le_trans (hmono 33 64 (by decide)) hlarge)
  change G6DCertificate m h t time p pExp h f
  refine {
    baseSize := hm
    target := htarget
    window := hwindow
    kernel := hkernel
    topFamily := ?_
    topError := ?_
    width := ?_
    depth := ?_
    baseLog := hbase
    depthLogStep := ?_
    baseDepth := ?_
    steps := ?_
    primeBound := hp
    timeBound := htime
    mean := hmean
    gap := hgap }
  · change beta≤(g8Back beta t (h-h)).familyExp
    rw [Nat.sub_self] <;> exact Nat.le_refl _
  · change 2≤(g8Back beta t (h-h)).errorExp
    rw [Nat.sub_self] <;> exact Nat.le_refl _
  · intro j _
    change 1≤(g8Profile beta t h R j).widthExp
    rw [g8_profile_width]; omega
  · intro j _; exact g8_depth_pos beta t h j
  · intro j _
    change (j+1)*(2*R)+R+R≤(j+1+1)*(2*R)
    rw [Nat.succ_mul (j+1) (2*R)]; omega
  · change (g8Back beta t (h-0)).familyExp+(g8Back beta t (h-0)).errorExp+6≤g6dRounds (g8Back beta t h)+4
    rw [Nat.sub_zero]; unfold g6dRounds; omega
  · intro j hj; exact g8_profile_step m beta t h R U L hb hu hL hR hm1 hm2 j hj

/-- The exact proposition retained by G7, with no new premise. -/
theorem g8_numeric_ready : g7NumericReady := by
  intro task cut _
  let Y := g8Y task cut
  let A := g8Scale task cut
  let m := g7Size task cut
  obtain ⟨ha,hlarge,hm,htime,hwin,hker,hp⟩ := g8_schedule task cut
  have hy : Y≤A := Nat.le_trans (Nat.le_succ _) (g8_succ_le_pow Y)
  exact ⟨A^4,A^5,Y,A^4,g8Profile (g6dBeta m (A^4)) (A^5) (A^4) (A^19),
    g8_certificate A m (g7Clock task m) task.modulus Y ha hm hlarge (g7_clock_target task m) hwin hker htime hp hy⟩

/-- G7 with the numerical existence premise discharged. -/
theorem g8_simultaneous_exists {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) :
    ∃ C : G6BWord → Bool, g7FullGI P C ∧
      (∀ task : G7Task, g6bFermatCheck task.modulus=true → ∀ bound,
        ∃ m, bound≤m ∧ g7Error P task m C) :=
  g7_simultaneous_exists P hd g8_numeric_ready

theorem g8_simultaneous_prefix {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (A : G6BWord → Bool) (cut : Nat) (hgi : g6cGIThrough P A cut) :
    ∃ C : G6BWord → Bool, g7FullGI P C ∧ g7Agree cut A C ∧
      (∀ task : G7Task, g6bFermatCheck task.modulus=true → ∀ bound,
        ∃ m, bound≤m ∧ g7Error P task m C) :=
  g7_simultaneous_prefix P hd g8_numeric_ready A cut hgi


#print axioms g8_succ_le_pow
#print axioms g8_pow_mono
#print axioms g8_mul_bound
#print axioms g8_sum4
#print axioms g8_pow2_sum
#print axioms g8_schedule
#print axioms g8_back_width
#print axioms g8_back_rounds_pos
#print axioms g8_factor_pos
#print axioms g8_depth_pos
#print axioms g8_rounds_step
#print axioms g8_round_factor_bound
#print axioms g8_back_bound
#print axioms g8_profile_width
#print axioms g8_profile_rounds
#print axioms g8_profile_factor
#print axioms g8_profile_step
#print axioms g8_survival_bound
#print axioms g8_certificate
#print axioms g8_numeric_ready
#print axioms g8_simultaneous_exists
#print axioms g8_simultaneous_prefix

end GlobalSingletonEncoding


/-! G9a: elementary prime arithmetic, using the existing integer-residue
interface. No changes to the operational machine or numeric contracts.
The definition of prime uses the ordinary natural factorization criterion.
The Euclidean recursion is bounded by a decreasing second argument.
The finite residue permutation is proved by list transport, not assumed.
-/
namespace GlobalSingletonEncoding

def g9Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d k : Nat, p=d*k → d=1 ∨ k=1

def g9Cong (p x y : Int) : Prop := ∃ k : Int, x=y+p*k

theorem g9_cong_refl (p x : Int) : g9Cong p x x := by
  exact ⟨0,by rw [Int.mul_zero,Int.add_zero]⟩

theorem g9_cong_symm (p x y : Int) (h : g9Cong p x y) : g9Cong p y x := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k,?_⟩
  rw [Int.mul_neg]
  omega

theorem g9_cong_trans (p x y z : Int) (hx : g9Cong p x y) (hy : g9Cong p y z) : g9Cong p x z := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  refine ⟨l+k,?_⟩
  rw [Int.mul_add]
  omega

theorem g9_cong_scale (p x y c : Int) (h : g9Cong p x y) : g9Cong p (c*x) (c*y) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨c*k,?_⟩
  calc
    c*x = c*(y+p*k) := congrArg (fun z => c*z) hk
    _ = c*y+p*(c*k) := by rw [Int.mul_add] <;> ac_rfl

theorem g9_cong_mul (p x y a b : Int) (hx : g9Cong p x y) (ha : g9Cong p a b) :
    g9Cong p (x*a) (y*b) := by
  have h1 := g9_cong_scale p x y a hx
  have h2 := g9_cong_scale p a b y ha
  rw [Int.mul_comm a x,Int.mul_comm a y] at h1
  exact g9_cong_trans p (x*a) (y*a) (y*b) h1 h2

/-- Two representatives of one residue in [0,p) must coincide. -/
theorem g9_small_congr (p x y : Int) (hp : 0<p) (hx : 0≤x ∧ x<p) (hy : 0≤y ∧ y<p)
    (h : g9Cong p x y) : x=y := by
  obtain ⟨k,hk⟩ := h
  by_cases hzero : k=0
  · subst k; rw [Int.mul_zero,Int.add_zero] at hk; exact hk
  · by_cases hpos : 0<k
    · have hh := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤p by omega)
      rw [Int.mul_one] at hh
      omega
    · have hh := Int.mul_le_mul_of_nonneg_left (show k≤-1 by omega) (show 0≤p by omega)
      rw [Int.mul_neg,Int.mul_one] at hh
      omega

theorem g9_residue_congr (p x : Int) : g9Cong p x (x%p) :=
  ⟨x/p,(Int.emod_add_mul_ediv x p).symm⟩

theorem g9_congr_mod (p x y : Int) (hp : 0<p) (h : g9Cong p x y) : x%p=y%p := by
  obtain ⟨k,hk⟩ := h
  have hx := Int.emod_add_mul_ediv x p
  have hy := Int.emod_add_mul_ediv y p
  apply g9_small_congr p (x%p) (y%p) hp
    ⟨Int.emod_nonneg x (by omega),Int.emod_lt_of_pos x hp⟩
    ⟨Int.emod_nonneg y (by omega),Int.emod_lt_of_pos y hp⟩
  refine ⟨y/p+k-x/p,?_⟩
  rw [Int.mul_sub,Int.mul_add]
  omega

/-- Euclid's algorithm with integer Bezout and divisibility witnesses.
The first argument bounds the nonnegative second operand. -/
theorem g9_bezout : ∀ (fuel : Nat) (a b : Int), 0<a → 0≤b → b≤(fuel : Int) →
    ∃ d : Int, 0<d ∧ ∃ u v k l : Int, d=a*u+b*v ∧ a=d*k ∧ b=d*l
  | 0,a,b,ha,hb,hfuel => by
    have hz : b=0 := by omega
    subst b
    exact ⟨a,ha,1,0,1,0,by simp,by rw [Int.mul_one],by rw [Int.mul_zero]⟩
  | n+1,a,b,ha,hb,hfuel => by
    by_cases hz : b=0
    · subst b
      exact ⟨a,ha,1,0,1,0,by simp,by rw [Int.mul_one],by rw [Int.mul_zero]⟩
    · have hpos : 0<b := by omega
      let r := a%b
      let q := a/b
      have hr : 0≤r := Int.emod_nonneg a (by omega)
      have hlt : r<b := Int.emod_lt_of_pos a hpos
      have hf : r≤(n : Int) := by omega
      have ha' : a=r+b*q := (Int.emod_add_mul_ediv a b).symm
      obtain ⟨d,hd,u,v,k,l,hcomb,hbk,hrl⟩ := g9_bezout n b r hpos hr hf
      refine ⟨d,hd,v,u-q*v,l+k*q,k,?_,?_,hbk⟩
      · calc
          d = b*u+r*v := hcomb
          _ = a*v+b*(u-q*v) := by
            rw [ha',Int.mul_sub,Int.add_mul]
            have he : (b*q)*v=b*(q*v) := Int.mul_assoc _ _ _
            rw [he] <;> omega
      · calc
          a = r+b*q := ha'
          _ = d*(l+k*q) := by rw [hrl,hbk,Int.mul_add,Int.mul_assoc]

theorem g9_factor_positive (d k : Int) (hd : 0<d) (h : 0<d*k) : 0<k := by
  by_cases hk : 0<k
  · exact hk
  · have hh := Int.mul_le_mul_of_nonneg_left (show k≤0 by omega) (show 0≤d by omega)
    rw [Int.mul_zero] at hh
    omega

theorem g9_factor_le (d k : Int) (hd : 0<d) (h : 0<d*k) : d≤d*k := by
  have hk := g9_factor_positive d k hd h
  have hh := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤d by omega)
  simpa only [Int.mul_one] using hh

theorem g9_prime_int_factor (p : Nat) (hp : g9Prime p) (d k : Int)
    (hd : 0<d) (hk : 0<k) (he : (p : Int)=d*k) : d=1 ∨ d=(p : Int) := by
  have hdc : (d.toNat : Int)=d := by omega
  have hkc : (k.toNat : Int)=k := by omega
  have hcast : (p : Int)=((d.toNat*k.toNat : Nat) : Int) := by
    rw [g4e_cast_mul,hdc,hkc]
    exact he
  have hn : p=d.toNat*k.toNat := by omega
  rcases hp.2 d.toNat k.toNat hn with h1 | h2
  · exact Or.inl (by omega)
  · have hk1 : k=1 := by omega
    rw [hk1,Int.mul_one] at he
    exact Or.inr he.symm

/-- Every nonzero prime residue has an explicit integral Bezout inverse. -/
theorem g9_prime_inverse (p : Nat) (hp : g9Prime p) (a : Int) (ha : 0<a) (hlt : a<(p : Int)) :
    ∃ u v : Int, (1 : Int)=(p : Int)*u+a*v := by
  have hprime := hp.1
  obtain ⟨d,hd,u,v,k,l,hcomb,hp',ha'⟩ := g9_bezout p (p : Int) a (by omega) (by omega) (by omega)
  have hk : 0<k := g9_factor_positive d k hd (by rw [← hp']; omega)
  have hda : d≤a := by
    rw [ha']
    exact g9_factor_le d l hd (by rw [← ha']; exact ha)
  rcases g9_prime_int_factor p hp d k hd hk hp' with h1 | h2
  · exact ⟨u,v,h1.symm.trans hcomb⟩
  · exact False.elim (by omega)

theorem g9_prime_cancel (p : Nat) (hp : g9Prime p) (a x y : Int)
    (ha : 0<a) (hlt : a<(p : Int)) (h : g9Cong (p : Int) (a*x) (a*y)) :
    g9Cong (p : Int) x y := by
  obtain ⟨u,v,hi⟩ := g9_prime_inverse p hp a ha hlt
  have hinv : g9Cong (p : Int) (a*v) 1 := by
    refine ⟨-u,?_⟩
    rw [Int.mul_neg]
    omega
  have hx := g9_cong_scale (p : Int) (a*v) 1 x hinv
  have hy := g9_cong_scale (p : Int) (a*v) 1 y hinv
  have hxy := g9_cong_scale (p : Int) (a*x) (a*y) v h
  rw [Int.mul_one] at hx hy
  have ex : x*(a*v)=v*(a*x) := by ac_rfl
  have ey : y*(a*v)=v*(a*y) := by ac_rfl
  rw [ex] at hx
  rw [ey] at hy
  exact g9_cong_trans _ _ _ _ (g9_cong_symm _ _ _ hx) (g9_cong_trans _ _ _ _ hxy hy)

theorem g9_prime_residue_injective (p : Nat) (hp : g9Prime p) (a x y : Int)
    (ha : 0<a) (hlt : a<(p : Int)) (hx : 0≤x ∧ x<(p : Int)) (hy : 0≤y ∧ y<(p : Int))
    (he : (a*x)%(p : Int)=(a*y)%(p : Int)) : x=y := by
  have hprime := hp.1
  apply g9_small_congr (p : Int) x y (by omega) hx hy
  exact g9_prime_cancel p hp a x y ha hlt (g6_mod_multiple (p : Int) (a*x) (a*y) he)

theorem g9_nonzero_residue (p : Nat) (hp : g9Prime p) (a x : Int)
    (ha : 0<a) (hal : a<(p : Int)) (hx : 0<x) (hxl : x<(p : Int)) :
    0<(a*x)%(p : Int) ∧ (a*x)%(p : Int)<(p : Int) := by
  have hprime := hp.1
  have hpos : 0<(p : Int) := by omega
  have hn := Int.emod_nonneg (a*x) (by omega : (p : Int) ≠ 0)
  have hl := Int.emod_lt_of_pos (a*x) hpos
  refine ⟨?_,hl⟩
  by_cases he : (a*x)%(p : Int)=0
  · have h0 : (a*0)%(p : Int)=0 := by rw [Int.mul_zero]; simp
    have hz := g9_prime_residue_injective p hp a x 0 ha hal ⟨by omega,hxl⟩ ⟨by omega,hpos⟩ (he.trans h0.symm)
    omega
  · omega

/-! The complete residue list [n,...,1], with no zero or repetitions. -/
def g9Residues : Nat → List Int
  | 0 => []
  | n+1 => (Int.ofNat (n+1))::g9Residues n

theorem g9_residue_length : ∀ n, (g9Residues n).length=n
  | 0 => rfl
  | n+1 => by simp only [g9Residues,List.length_cons,g9_residue_length n]

theorem g9_residue_mem : ∀ n (x : Int), x∈g9Residues n ↔ 0<x ∧ x≤(n : Int)
  | 0,x => by
    constructor
    · intro h; cases h
    · rintro ⟨h1,h2⟩; exact False.elim (by omega)
  | n+1,x => by
    rw [g9Residues,List.mem_cons,g9_residue_mem n x]
    constructor
    · rintro (h|h)
      · rw [h]
        change 0<(↑(n+1) : Int) ∧ (↑(n+1) : Int)≤↑(n+1)
        exact ⟨by omega, Int.le_refl _⟩
      · exact ⟨h.1,by have hh:=h.2; omega⟩
    · intro h
      by_cases he : x=(Int.ofNat (n+1))
      · exact Or.inl he
      · have he' : x ≠ (↑(n+1) : Int) := he
        exact Or.inr ⟨h.1,by have hh:=h.2; omega⟩

theorem g9_residue_nodup : ∀ n, (g9Residues n).Nodup
  | 0 => List.nodup_nil
  | n+1 => by
    apply List.nodup_cons.mpr
    refine ⟨?_,g9_residue_nodup n⟩
    intro h
    have hh := (g9_residue_mem n _).mp h
    have he : (↑(n+1) : Int)≤↑n := hh.2
    omega

def g9Prod : List Int → Int
  | [] => 1
  | x::xs => x*g9Prod xs

theorem g9_prod_append : ∀ xs ys, g9Prod (xs++ys)=g9Prod xs*g9Prod ys
  | [],ys => by simp only [List.nil_append,g9Prod,Int.one_mul]
  | x::xs,ys => by simp only [List.cons_append,g9Prod,g9_prod_append xs ys,Int.mul_assoc]

/-- Equal length and inclusion from a repetition-free finite list suffice
for equality of products. Proof removes a single occurrence at each step. -/
theorem g9_prod_transport : ∀ xs ys : List Int, xs.Nodup → xs.length=ys.length →
    (∀ x, x∈xs → x∈ys) → g9Prod xs=g9Prod ys
  | [],[],_,_,_ => rfl
  | [],_::_,_,h,_ => by cases h
  | x::xs,ys,hn,hl,hm => by
    obtain ⟨pre,post,he⟩ := split_at_member x ys (hm x (List.Mem.head _))
    subst ys
    have hnd := List.nodup_cons.mp hn
    have hlen : xs.length=(pre++post).length := by
      simp only [List.length_cons,List.length_append] at hl ⊢
      omega
    have hsub : ∀ y, y∈xs → y∈pre++post := by
      intro y hy
      have hyx : y≠x := fun hh => hnd.1 (hh ▸ hy)
      exact mem_without_middle y x pre post hyx (hm y (List.mem_cons_of_mem x hy))
    have hi := g9_prod_transport xs (pre++post) hnd.2 hlen hsub
    change x*g9Prod xs=g9Prod (pre++x::post)
    rw [hi,g9_prod_append pre post,g9_prod_append pre (x::post)]
    change x*(g9Prod pre*g9Prod post)=g9Prod pre*(x*g9Prod post)
    ac_rfl

/-- Multiplication by a nonzero residue permutes the complete nonzero list.
We need only product equality, derived from finite cardinality. -/
theorem g9_residue_product (p : Nat) (hp : g9Prime p) (a : Int)
    (ha : 0<a) (hlt : a<(p : Int)) :
    g9Prod ((g9Residues (p-1)).map (fun x => (a*x)%(p : Int))) = g9Prod (g9Residues (p-1)) := by
  let xs := g9Residues (p-1)
  let f := fun x : Int => (a*x)%(p : Int)
  have hprime := hp.1
  have hrange : ∀ x, x∈xs → 0<x ∧ x<(p : Int) := by
    intro x hx
    obtain ⟨h1,h2⟩ := (g9_residue_mem (p-1) x).mp hx
    exact ⟨h1,by omega⟩
  apply g9_prod_transport (xs.map f) xs
  · apply g6b_map_nodup f xs (g9_residue_nodup (p-1))
    intro x hx y hy he
    have hx' := hrange x hx
    have hy' := hrange y hy
    exact g9_prime_residue_injective p hp a x y ha hlt ⟨by omega, hx'.2⟩ ⟨by omega,hy'.2⟩ he
  · simp only [List.length_map]
  · intro y hy
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hy
    subst y
    change (a*x)%(p : Int)∈xs
    have hx' := hrange x hx
    obtain ⟨h1,h2⟩ := g9_nonzero_residue p hp a x ha hlt hx'.1 hx'.2
    apply (g9_residue_mem (p-1) _).mpr
    exact ⟨h1,by omega⟩

theorem g9_prod_scaled (p a : Int) : ∀ xs : List Int,
    g9Cong p (a^xs.length*g9Prod xs) (g9Prod (xs.map (fun x => (a*x)%p)))
  | [] => by
    change g9Cong p (a^0*1) 1
    rw [Int.pow_zero,Int.one_mul]
    exact g9_cong_refl _ _
  | x::xs => by
    have h := g9_cong_mul p (a*x) ((a*x)%p) (a^xs.length*g9Prod xs)
      (g9Prod (xs.map (fun x => (a*x)%p))) (g9_residue_congr p (a*x)) (g9_prod_scaled p a xs)
    have he : a^(x::xs).length*g9Prod (x::xs)=(a*x)*(a^xs.length*g9Prod xs) := by
      simp only [List.length_cons,Int.pow_succ,g9Prod]
      ac_rfl
    rw [he]
    exact h

theorem g9_prod_cancel (p : Nat) (hp : g9Prime p) (a b : Int) : ∀ xs : List Int,
    (∀ x, x∈xs → 0<x ∧ x<(p : Int)) →
    g9Cong (p : Int) (g9Prod xs*a) (g9Prod xs*b) → g9Cong (p : Int) a b
  | [],_,h => by simpa only [g9Prod,Int.one_mul] using h
  | x::xs,hall,h => by
    have hx := hall x (List.Mem.head _)
    simp only [g9Prod,Int.mul_assoc] at h
    have ht := g9_prime_cancel p hp x (g9Prod xs*a) (g9Prod xs*b) hx.1 hx.2 h
    exact g9_prod_cancel p hp a b xs (fun y hy => hall y (List.mem_cons_of_mem x hy)) ht

/-- Fermat's little theorem for each nonzero residue, by the finite
permutation argument. No supplied arithmetic oracle. -/
theorem g9_fermat_nonzero (p : Nat) (hp : g9Prime p) (a : Int) (ha : 0<a) (hlt : a<(p : Int)) :
    a^(p-1)%(p : Int)=1 := by
  let xs := g9Residues (p-1)
  have hprime := hp.1
  have h := g9_prod_scaled (p : Int) a xs
  have hlen : xs.length=p-1 := g9_residue_length (p-1)
  have hprod := g9_residue_product p hp a ha hlt
  change g9Cong (p : Int) (a^xs.length*g9Prod xs) (g9Prod (xs.map (fun x => (a*x)%(p : Int)))) at h
  rw [hlen] at h
  change g9Prod (xs.map (fun x => (a*x)%(p : Int)))=g9Prod xs at hprod
  rw [hprod,Int.mul_comm (a^(p-1))] at h
  have h' : g9Cong (p : Int) (g9Prod xs*a^(p-1)) (g9Prod xs*1) := by simpa only [Int.mul_one] using h
  have hc := g9_prod_cancel p hp (a^(p-1)) 1 xs (fun x hx => by
    obtain ⟨h1,h2⟩ := (g9_residue_mem (p-1) x).mp hx
    exact ⟨h1,by omega⟩) h'
  have hm := g9_congr_mod (p : Int) (a^(p-1)) 1 (by omega) hc
  rw [Int.emod_eq_of_lt (by omega : (0 : Int)≤1) (by omega : (1 : Int)<(p : Int))] at hm
  exact hm

/-- The unchanged historical finite Fermat checker succeeds for every prime. -/
theorem g9_prime_check (p : Nat) (hp : g9Prime p) : g6bFermatCheck p=true := by
  have hprime := hp.1
  unfold g6bFermatCheck
  apply (tc2_and_spec _ _).mpr
  refine ⟨decide_eq_true hprime,(tc2_all_spec _ _).mpr ?_⟩
  intro r hr
  have hlt := (digitAlphabet_mem p r).mp hr
  apply decide_eq_true
  by_cases hz : r=0
  · subst r
    have he : p-1=(p-2)+1 := by omega
    rw [he,Int.pow_succ]
    change (0 : Int)^(p-2)*0%(p : Int)=g6I (decide (0≠0))
    simp [g6I]
  · rw [g9_fermat_nonzero p hp (r : Int) (by omega) (by omega)]
    simp [g6I,hz]

/-- Conversely the complete checker rejects every composite modulus,
including composite numbers satisfying Fermat for their units. -/
theorem g9_check_prime (p : Nat) (h : g6bFermatCheck p=true) : g9Prime p := by
  have hp := g6b_fermat_check_ge p h
  refine ⟨hp,?_⟩
  intro d k he
  by_cases hd : d=1
  · exact Or.inl hd
  · by_cases hk : k=1
    · exact Or.inr hk
    · have hdpos : 2≤d := by
        by_cases hz : d=0
        · subst d; rw [Nat.zero_mul] at he; omega
        · omega
      have hkpos : 2≤k := by
        by_cases hz : k=0
        · subst k; rw [Nat.mul_zero] at he; omega
        · omega
      have hlt : d<p := by
        have hl := Nat.mul_le_mul_left d hkpos
        rw [← he] at hl
        change d*2≤p at hl
        omega
      have hf := g6b_fermat_check_sound p h (d : Int)
      have hr : (d : Int)%(p : Int)=(d : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hr] at hf
      have hb : decide ((d : Int)≠0)=true := decide_eq_true (by omega)
      rw [hb] at hf
      change (d : Int)^(p-1)%(p : Int)=1 at hf
      have h1 : (1 : Int)%(p : Int)=1 := Int.emod_eq_of_lt (by omega) (by omega)
      obtain ⟨j,hj⟩ := g6_mod_multiple (p : Int) ((d : Int)^(p-1)) 1 (hf.trans h1.symm)
      have hs : p-1=(p-2)+1 := by omega
      have hcast : (p : Int)=(d : Int)*(k : Int) := by
        have hh : (p : Int)=((d*k : Nat) : Int) := congrArg (fun n : Nat => (n : Int)) he
        simpa only [g4e_cast_mul] using hh
      rw [hs,Int.pow_succ,hcast] at hj
      have hh : (d : Int)*((d : Int)^(p-2)-(k : Int)*j)=1 := by
        rw [Int.mul_sub,← Int.mul_assoc,Int.mul_comm (d : Int) ((d : Int)^(p-2))]
        omega
      exact False.elim (g6_no_unit_multiple (d : Int) _ (by omega) hh)

theorem g9_prime_check_iff (p : Nat) : g6bFermatCheck p=true ↔ g9Prime p :=
  ⟨g9_check_prime p,g9_prime_check p⟩

theorem g9_prime_indicator (p : Nat) (hp : g9Prime p) : g6FermatIndicator p :=
  g6b_fermat_check_sound p (g9_prime_check p hp)

/-- The old diagonal oracle now covers ordinary prime moduli, without a
separately supplied residue certificate or numerical readiness premise. -/
theorem g9_simultaneous_prime {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P) :
    ∃ C : G6BWord → Bool, g7FullGI P C ∧
      (∀ task : G7Task, g9Prime task.modulus → ∀ bound,
        ∃ m, bound≤m ∧ g7Error P task m C) := by
  obtain ⟨C,hGI,h⟩ := g8_simultaneous_exists P hd
  exact ⟨C,hGI,fun task hp bound => h task (g9_prime_check task.modulus hp) bound⟩

theorem g9_prime_prefix {σ : Type} (P : G6CProgram σ) (hd : g6cDiscipline P)
    (A : G6BWord → Bool) (cut : Nat) (hgi : g6cGIThrough P A cut) :
    ∃ C : G6BWord → Bool, g7FullGI P C ∧ g7Agree cut A C ∧
      (∀ task : G7Task, g9Prime task.modulus → ∀ bound,
        ∃ m, bound≤m ∧ g7Error P task m C) := by
  obtain ⟨C,hGI,ha,h⟩ := g8_simultaneous_prefix P hd A cut hgi
  exact ⟨C,hGI,ha,fun task hp bound => h task (g9_prime_check task.modulus hp) bound⟩

/-! A concrete operational unambiguous verifier for the coded language.
This proves path multiplicity at the GI1 reduction interface. It does not
assert that an arbitrary supplied machine numbering includes this verifier.
The clock counts loading, binary guessing, and the final query. -/
inductive G9VerifyState where
  | load (row : G6BWord) (remaining : Nat)
  | guess (row «prefix» : G6BWord) (remaining : Nat)
  | done (ok : Bool)

def g9VerifyStep : G9VerifyState → G6BAction G9VerifyState
  | .load row 0 => .step (.guess row [] row.length)
  | .load row (n+1) => .step (.load row n)
  | .guess row «prefix» 0 => .ask (row++«prefix») (.done false) (.done true)
  | .guess row «prefix» (n+1) => .fork (.guess row («prefix»++[false]) n) (.guess row («prefix»++[true]) n)
  | .done b => .halt b

def g9VerifyTape : G9VerifyState → Nat
  | .load row n => row.length-n
  | .guess row «prefix» _ => row.length+«prefix».length
  | .done _ => 0

def g9Verifier : G6CProgram G9VerifyState :=
  ⟨g9VerifyStep,fun _ row => .load row row.length,g9VerifyTape⟩

theorem g9_verifier_discipline : g6cDiscipline g9Verifier := by
  refine ⟨fun _ row => Nat.sub_self row.length,?_⟩
  intro c
  cases c with
  | done b => exact True.intro
  | load row n =>
    cases n with
    | zero =>
      change row.length+0≤row.length-0+1
      omega
    | succ n =>
      change row.length-n≤row.length-(n+1)+1
      omega
  | guess row «prefix» n =>
    cases n with
    | zero =>
      change (row++«prefix»).length≤row.length+«prefix».length ∧ 0≤row.length+«prefix».length+1 ∧ 0≤row.length+«prefix».length+1
      simp only [List.length_append]
      exact ⟨Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩
    | succ n =>
      change row.length+(«prefix»++[false]).length≤row.length+«prefix».length+1 ∧
        row.length+(«prefix»++[true]).length≤row.length+«prefix».length+1
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_assoc]
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩

/-- Exactly one branch for each possible suffix word; no accidental
multiplicity from the encoding or the deterministic load transitions. -/
theorem g9_guess_count (A : G6BWord → Bool) (row : G6BWord) : ∀ n «prefix»,
    g6bCount g9VerifyStep A (n+1) (.guess row «prefix» n) =
      g6Sum (fun v => g6I (A (row++(«prefix»++v)))) (finiteWords [false,true] n)
  | 0,«prefix» => by
    change (if A (row++«prefix») then g6I true else g6I false) =
      g6I (A (row++(«prefix»++[])))+0
    rw [List.append_nil,Int.add_zero] <;> cases A (row++«prefix») <;> rfl
  | n+1,«prefix» => by
    change g6bCount g9VerifyStep A (n+1) (.guess row («prefix»++[false]) n) +
      g6bCount g9VerifyStep A (n+1) (.guess row («prefix»++[true]) n) = _
    rw [g9_guess_count A row n («prefix»++[false]),g9_guess_count A row n («prefix»++[true])]
    simp only [finiteWords,expandWords,prependWords,List.append_nil,g6_sum_append,g6_sum_map,
      List.append_assoc,List.cons_append,List.nil_append]

theorem g9_load_count (A : G6BWord → Bool) (row : G6BWord) : ∀ n,
    g6bCount g9VerifyStep A (n+(row.length+2)) (.load row n) =
      g6Sum (fun v => g6I (A (row++v))) (finiteWords [false,true] row.length)
  | 0 => by
    have he : 0+(row.length+2)=(row.length+1)+1 := by omega
    rw [he]
    change g6bCount g9VerifyStep A (row.length+1) (.guess row [] row.length) = _
    have h := g9_guess_count A row row.length []
    simpa only [List.nil_append] using h
  | n+1 => by
    have he : n+1+(row.length+2)=(n+(row.length+2))+1 := by omega
    rw [he]
    exact g9_load_count A row n

theorem g9_verifier_count (A : G6BWord → Bool) (row : G6BWord) (i : Nat) :
    g6bCount g9Verifier.step A (2*row.length+2) (g9Verifier.initial i row) =
      g6Sum (fun v => g6I (A (row++v))) (finiteWords [false,true] row.length) := by
  have h := g9_load_count A row row.length
  have he : row.length+(row.length+2)=2*row.length+2 := by omega
  rw [he] at h
  exact h

theorem g9_indicator_absent (y : G6BWord) (xs : List G6BWord) (h : y∉xs) :
    g6Sum (fun v => g6I (decide (v=y))) xs=0 := by
  calc
    _ = g6Sum (fun _ : G6BWord => (0 : Int)) xs := by
      apply g6_sum_congr
      intro v hv
      have he : v≠y := fun eq => h (eq ▸ hv)
      have hb : decide (v=y)=false := by
        cases ht : decide (v=y) with
        | false => rfl
        | true => exact False.elim (he (of_decide_eq_true ht))
      rw [hb] <;> rfl
    _ = 0 := g6_sum_zero xs

theorem g9_indicator_once (y : G6BWord) : ∀ xs : List G6BWord, xs.Nodup → y∈xs →
    g6Sum (fun v => g6I (decide (v=y))) xs=1
  | [],_,h => False.elim (List.not_mem_nil h)
  | x::xs,hn,hm => by
    have hnd := List.nodup_cons.mp hn
    by_cases he : x=y
    · subst x
      change g6I (decide (y=y))+g6Sum (fun v => g6I (decide (v=y))) xs=1
      rw [g9_indicator_absent y xs hnd.1,Int.add_zero] <;> simp [g6I]
    · have ht : y∈xs := by
        rcases List.mem_cons.mp hm with h|h
        · exact False.elim (he h.symm)
        · exact h
      change g6I (decide (x=y))+g6Sum (fun v => g6I (decide (v=y))) xs=1
      rw [g9_indicator_once y xs hnd.2 ht]
      have hb : decide (x=y)=false := by
        cases hc : decide (x=y) with
        | false => rfl
        | true => exact False.elim (he (of_decide_eq_true hc))
      rw [hb] <;> rfl

/-- The exact accepting count of the witness verifier is the Boolean
indicator of acceptance of the encoded computation, not just <=1. -/
theorem g9_gi_verifier_count {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool)
    (row : G6BWord) (i : Nat) (hgi : g6cGIAt P A row) :
    g6bCount g9Verifier.step A (2*row.length+2) (g9Verifier.initial i row) =
      g6I (decide (0<g6cCountCode P A row)) := by
  obtain ⟨y,hlen,hy⟩ := g6c_gi_full_suffix P A row hgi
  let xs := finiteWords [false,true] row.length
  have hm : y∈xs := (finiteWords_mem [false,true] row.length y).mpr ⟨hlen,fun b _ => by cases b <;> simp⟩
  have hnd : xs.Nodup := finiteWords_nodup [false,true] (by decide) row.length
  rw [g9_verifier_count A row i]
  change g6Sum (fun v => g6I (A (row++v))) xs = _
  by_cases hc : 0<g6cCountCode P A row
  · rw [decide_eq_true hc]
    change _ = 1
    calc
      _ = g6Sum (fun v => g6I (decide (v=y))) xs := by
        apply g6_sum_congr
        intro v hv
        apply congrArg g6I
        apply g3b_bool_eq
        have h := hy v ((finiteWords_mem [false,true] row.length v).mp hv).1
        exact ⟨fun ht => decide_eq_true (h.mp ht).2,fun ht => h.mpr ⟨hc,of_decide_eq_true ht⟩⟩
      _ = 1 := g9_indicator_once y xs hnd hm
  · have hb : decide (0<g6cCountCode P A row)=false := by
      cases ht : decide (0<g6cCountCode P A row) with
      | false => rfl
      | true => exact False.elim (hc (of_decide_eq_true ht))
    rw [hb]
    change _ = 0
    calc
      _ = g6Sum (fun _ : G6BWord => (0 : Int)) xs := by
        apply g6_sum_congr
        intro v hv
        have h := hy v ((finiteWords_mem [false,true] row.length v).mp hv).1
        cases ht : A (row++v) with
        | false => rfl
        | true => exact False.elim (hc (h.mp ht).1)
      _ = 0 := g6_sum_zero xs

/-- A valid code for a clocked computation has a witness verifier of
linear time in the code length, with precisely 0 or 1 accepting branches.
Code construction from a conventional input and clock is a separate step. -/
theorem g9_encoded_verifier_count {σ : Type} (P : G6CProgram σ) (A : G6BWord → Bool)
    (hgi : g7FullGI P A) (c : G6CCode) (i : Nat) :
    g6bCount g9Verifier.step A (2*(g6cEncode c).length+2) (g9Verifier.initial i (g6cEncode c)) =
      g6I (decide (0<g6bCount P.step A c.ticks (P.initial c.machine c.input))) := by
  have hn : 0<(g6cEncode c).length := by rw [g6c_encode_length]; omega
  have h := g9_gi_verifier_count P A (g6cEncode c) i (hgi _ hn)
  simpa only [g6cCountCode,g6c_decode_roundtrip] using h


/-- Remaining actions of the concrete verifier. Every non-halt transition
reduces this rank by exactly one, including both fork and answer branches. -/
def g9VerifyRank : G9VerifyState → Nat
  | .load row n => n+row.length+2
  | .guess _ _ n => n+1
  | .done _ => 0

theorem g9_verifier_rank (c : G9VerifyState) :
    match g9VerifyStep c with
    | .halt _ => g9VerifyRank c=0
    | .step d => g9VerifyRank c=g9VerifyRank d+1
    | .fork l r => g9VerifyRank c=g9VerifyRank l+1 ∧ g9VerifyRank c=g9VerifyRank r+1
    | .ask _ l r => g9VerifyRank c=g9VerifyRank l+1 ∧ g9VerifyRank c=g9VerifyRank r+1 := by
  cases c with
  | done b => rfl
  | load row n => cases n <;> simp only [g9VerifyStep,g9VerifyRank] <;> omega
  | guess row «prefix» n => cases n <;> exact ⟨rfl,rfl⟩

theorem g9_verifier_initial_rank (i : Nat) (row : G6BWord) :
    g9VerifyRank (g9Verifier.initial i row)=2*row.length+2 := by
  change row.length+row.length+2=2*row.length+2
  omega

#print axioms g9_cong_refl
#print axioms g9_cong_symm
#print axioms g9_cong_trans
#print axioms g9_cong_scale
#print axioms g9_cong_mul
#print axioms g9_small_congr
#print axioms g9_residue_congr
#print axioms g9_congr_mod
#print axioms g9_bezout
#print axioms g9_factor_positive
#print axioms g9_factor_le
#print axioms g9_prime_int_factor
#print axioms g9_prime_inverse
#print axioms g9_prime_cancel
#print axioms g9_prime_residue_injective
#print axioms g9_nonzero_residue
#print axioms g9_residue_length
#print axioms g9_residue_mem
#print axioms g9_residue_nodup
#print axioms g9_prod_append
#print axioms g9_prod_transport
#print axioms g9_residue_product
#print axioms g9_prod_scaled
#print axioms g9_prod_cancel
#print axioms g9_fermat_nonzero
#print axioms g9_prime_check
#print axioms g9_check_prime
#print axioms g9_prime_check_iff
#print axioms g9_prime_indicator
#print axioms g9_simultaneous_prime
#print axioms g9_prime_prefix
#print axioms g9_verifier_discipline
#print axioms g9_guess_count
#print axioms g9_load_count
#print axioms g9_verifier_count
#print axioms g9_indicator_absent
#print axioms g9_indicator_once
#print axioms g9_gi_verifier_count
#print axioms g9_encoded_verifier_count
#print axioms g9_verifier_rank
#print axioms g9_verifier_initial_rank

end GlobalSingletonEncoding


/-! G9b: finite-control tape machines with exact path multiplicities.
A finite choice list is compiled to binary choices with a rejecting tail.
The original clock is part of the compiled state, so more simulator time
cannot accept an originally timed-out branch. A concrete enumerable tape
language and a GI1 verification descriptor share one indexed program.
-/
namespace GlobalSingletonEncoding

inductive G9BAction (σ : Type) where
  | halt (ok : Bool)
  | step (next : σ)
  | choices (next : List σ)
  | ask (word : G6BWord) (lo hi : σ)

def g9bNativeCount {σ : Type} (step : σ → G9BAction σ) (A : G6BWord → Bool) : Nat → σ → Int
  | 0,c => match step c with
    | .halt b => g6I b
    | _ => 0
  | t+1,c => match step c with
    | .halt b => g6I b
    | .step d => g9bNativeCount step A t d
    | .choices ds => g6Sum (fun d => g9bNativeCount step A t d) ds
    | .ask q l r => if A q then g9bNativeCount step A t r else g9bNativeCount step A t l

inductive G9BCompiled (σ : Type) where
  | run (conf : σ) (fuel : Nat)
  | select (pending : List σ) (fuel : Nat)

def g9bCompileStep {σ : Type} (step : σ → G9BAction σ) : G9BCompiled σ → G6BAction (G9BCompiled σ)
  | .run c 0 => match step c with
    | .halt b => .halt b
    | _ => .halt false
  | .run c (t+1) => match step c with
    | .halt b => .halt b
    | .step d => .step (.run d t)
    | .choices ds => .step (.select ds t)
    | .ask q l r => .ask q (.run l t) (.run r t)
  | .select [] _ => .halt false
  | .select (d::ds) t => .fork (.run d t) (.select ds t)

def g9bChoiceBound {σ : Type} (step : σ → G9BAction σ) (B : Nat) : Prop :=
  ∀ c, match step c with
  | .choices ds => ds.length+1 ≤ B
  | _ => True

/-- A branch list is summed with multiplicity. The empty tail rejects. -/
theorem g9b_select_count {σ : Type} (step : σ → G9BAction σ) (A : G6BWord → Bool) (B t : Nat)
    (ih : ∀ d k, B*t≤k → g6bCount (g9bCompileStep step) A k (.run d t)=g9bNativeCount step A t d) :
    ∀ (ds : List σ) k, B*t+ds.length≤k →
      g6bCount (g9bCompileStep step) A k (.select ds t)=g6Sum (fun d => g9bNativeCount step A t d) ds
  | [],k,_ => by cases k <;> rfl
  | d::ds,0,h => by simp only [List.length_cons] at h; omega
  | d::ds,k+1,h => by
    have hlen : B*t+ds.length≤k := by simp only [List.length_cons] at h; omega
    have hrun : B*t≤k := by omega
    simp only [g9bCompileStep,g6bCount,g6Sum,ih d k hrun,g9b_select_count step A B t ih ds k hlen]

/-- Exact source-clock semantics at every sufficiently long target clock.
No accepting branch is collapsed, even if two successor states coincide. -/
theorem g9b_compile_count {σ : Type} (step : σ → G9BAction σ) (A : G6BWord → Bool) (B : Nat)
    (hB : 1≤B) (hc : g9bChoiceBound step B) : ∀ t c k, B*t≤k →
    g6bCount (g9bCompileStep step) A k (.run c t)=g9bNativeCount step A t c
  | 0,c,k,_ => by cases k <;> cases he : step c <;> simp only [g9bCompileStep,g9bNativeCount,g6bCount,he,g6I] <;> rfl
  | t+1,c,0,h => by rw [Nat.mul_succ] at h; omega
  | t+1,c,k+1,h => by
    rw [Nat.mul_succ] at h
    have hrun : B*t≤k := by omega
    cases he : step c with
    | halt b => simp only [g9bCompileStep,g9bNativeCount,g6bCount,he]
    | step d =>
      simpa only [g9bCompileStep,g9bNativeCount,g6bCount,he] using g9b_compile_count step A B hB hc t d k hrun
    | choices ds =>
      have hb := hc c
      rw [he] at hb
      have hs : B*t+ds.length≤k := by omega
      simpa only [g9bCompileStep,g9bNativeCount,g6bCount,he] using
        g9b_select_count step A B t (fun d j hj => g9b_compile_count step A B hB hc t d j hj) ds k hs
    | ask q l r =>
      simp only [g9bCompileStep,g9bNativeCount,g6bCount,he,
        g9b_compile_count step A B hB hc t l k hrun,g9b_compile_count step A B hB hc t r k hrun]

/-! Every pending state uses the maximum tape size of its successors,
not an unchecked tape-size field. This includes unreachable states. -/
def g9bMax {σ : Type} (size : σ → Nat) : List σ → Nat
  | [] => 0
  | x::xs => max (size x) (g9bMax size xs)

theorem g9b_max_mem {σ : Type} (size : σ → Nat) : ∀ xs x, x ∈ xs → size x≤g9bMax size xs
  | [],_,h => False.elim (List.not_mem_nil h)
  | y::ys,x,h => by
    rcases List.mem_cons.mp h with he|ht
    · subst x; exact Nat.le_max_left _ _
    · exact Nat.le_trans (g9b_max_mem size ys x ht) (Nat.le_max_right _ _)

theorem g9b_max_le {σ : Type} (size : σ → Nat) (B : Nat) : ∀ xs,
    (∀ x, x∈xs → size x≤B) → g9bMax size xs≤B
  | [],_ => Nat.zero_le _
  | x::xs,h => by
    have h1 := h x (List.Mem.head _)
    have h2 := g9b_max_le size B xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    change max (size x) (g9bMax size xs)≤B
    by_cases he : size x≤g9bMax size xs
    · rw [Nat.max_eq_right he]; exact h2
    · rw [Nat.max_eq_left (by omega)]; exact h1

def g9bLocal {σ : Type} (step : σ → G9BAction σ) (tape : σ → Nat) : Prop :=
  ∀ c, match step c with
  | .halt _ => True
  | .step d => tape d≤tape c+1
  | .choices ds => ∀ d, d∈ds → tape d≤tape c+1
  | .ask q l r => q.length≤tape c ∧ tape l≤tape c+1 ∧ tape r≤tape c+1

def g9bBinaryLocal {σ : Type} (step : σ → G6BAction σ) (tape : σ → Nat) : Prop :=
  ∀ c, match step c with
  | .halt _ => True
  | .step d => tape d≤tape c+1
  | .fork l r => tape l≤tape c+1 ∧ tape r≤tape c+1
  | .ask q l r => q.length≤tape c ∧ tape l≤tape c+1 ∧ tape r≤tape c+1

def g9bCompileTape {σ : Type} (tape : σ → Nat) : G9BCompiled σ → Nat
  | .run c _ => tape c
  | .select ds _ => g9bMax tape ds

theorem g9b_compile_local {σ : Type} (step : σ → G9BAction σ) (tape : σ → Nat)
    (hl : g9bLocal step tape) : g9bBinaryLocal (g9bCompileStep step) (g9bCompileTape tape) := by
  intro x
  cases x with
  | run c t =>
    cases t with
    | zero => cases he : step c <;> simp only [g9bCompileStep,he]
    | succ t =>
      have h := hl c
      cases he : step c with
      | halt b => simp only [g9bCompileStep,he]
      | step d =>
        rw [he] at h
        simpa only [g9bCompileStep,he,g9bCompileTape] using h
      | choices ds =>
        rw [he] at h
        simpa only [g9bCompileStep,he,g9bCompileTape] using g9b_max_le tape (tape c+1) ds h
      | ask q l r =>
        rw [he] at h
        simpa only [g9bCompileStep,he,g9bCompileTape] using h
  | select ds t =>
    cases ds with
    | nil => exact True.intro
    | cons d ds =>
      have h1 : tape d≤max (tape d) (g9bMax tape ds) := Nat.le_max_left _ _
      have h2 : g9bMax tape ds≤max (tape d) (g9bMax tape ds) := Nat.le_max_right _ _
      change tape d≤max (tape d) (g9bMax tape ds)+1 ∧ g9bMax tape ds≤max (tape d) (g9bMax tape ds)+1
      exact ⟨by omega,by omega⟩

/-! Concrete finite-control tape language. Blank is 0, input symbols
are 1 and 2. The work tape is two unbounded stacks (blank padding).
Query words are built by append/clear and are asked literally. -/
abbrev G9BTable := List (List Nat)

inductive G9BInstr where
  | halt (ok : Bool)
  | jump (pc : Nat)
  | test (symbol lo hi : Nat)
  | write (symbol next : Nat)
  | left (next : Nat)
  | right (next : Nat)
  | append (bit : Bool) (next : Nat)
  | clear (next : Nat)
  | ask (lo hi : Nat)
  | choose (pcs : List Nat)

def g9bInstruction : List Nat → G9BInstr
  | [0] => .halt false
  | [1] => .halt true
  | [2,j] => .jump j
  | [3,s,l,h] => .test s l h
  | [4,s,j] => .write s j
  | [5,j] => .left j
  | [6,j] => .right j
  | [7,j] => .append false j
  | [8,j] => .append true j
  | [9,j] => .clear j
  | [10,l,h] => .ask l h
  | 11::js => .choose js
  | _ => .halt false

def g9bInstrWidth : G9BInstr → Nat
  | .choose js => js.length
  | _ => 0

def g9bFetch (tab : G9BTable) (pc : Nat) : G9BInstr :=
  g9bInstruction ((g6bAt pc tab).getD [])

structure G9BConfig where
  pc : Nat
  leftTape : List Nat
  rightTape : List Nat
  queryTape : G6BWord

def g9bHead : List Nat → Nat
  | [] => 0
  | x::_ => x

def g9bTail : List Nat → List Nat
  | [] => []
  | _::xs => xs

def g9bGoto (c : G9BConfig) (j : Nat) : G9BConfig := { c with pc := j }

def g9bInit (u : G6BWord) : G9BConfig := ⟨0,[],u.map (fun b => if b then 2 else 1),[]⟩

def g9bTapeSize (c : G9BConfig) : Nat := c.queryTape.length

def g9bStep (tab : G9BTable) (c : G9BConfig) : G9BAction G9BConfig :=
  match g9bFetch tab c.pc with
  | .halt b => .halt b
  | .jump j => .step (g9bGoto c j)
  | .test a l h => .step (g9bGoto c (if g9bHead c.rightTape=a then h else l))
  | .write a j => .step { c with pc := j, rightTape := a::g9bTail c.rightTape }
  | .left j => .step { c with pc := j, leftTape := g9bTail c.leftTape, rightTape := g9bHead c.leftTape::c.rightTape }
  | .right j => .step { c with pc := j, leftTape := g9bHead c.rightTape::c.leftTape, rightTape := g9bTail c.rightTape }
  | .append b j => .step { c with pc := j, queryTape := c.queryTape++[b] }
  | .clear j => .step { c with pc := j, queryTape := [] }
  | .ask l h => .ask c.queryTape (g9bGoto c l) (g9bGoto c h)
  | .choose js => .choices (js.map (g9bGoto c))

theorem g9b_tape_local (tab : G9BTable) : g9bLocal (g9bStep tab) g9bTapeSize := by
  intro c
  cases he : g9bFetch tab c.pc with
  | halt b => simp only [g9bStep,he]
  | jump j => simp only [g9bStep,he,g9bGoto,g9bTapeSize] <;> omega
  | test a l h => simp only [g9bStep,he,g9bGoto,g9bTapeSize] <;> omega
  | write a j => simp only [g9bStep,he,g9bTapeSize] <;> omega
  | left j => simp only [g9bStep,he,g9bTapeSize] <;> omega
  | right j => simp only [g9bStep,he,g9bTapeSize] <;> omega
  | append b j => simp only [g9bStep,he,g9bTapeSize,List.length_append,List.length_cons,List.length_nil] <;> omega
  | clear j => simp only [g9bStep,he,g9bTapeSize,List.length_nil] <;> omega
  | ask l h =>
    simp only [g9bStep,he,g9bGoto,g9bTapeSize]
    exact ⟨Nat.le_refl _,by omega,by omega⟩
  | choose js =>
    simp only [g9bStep,he]
    intro d hd
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hd
    subst d
    simp only [g9bGoto,g9bTapeSize]
    omega

def g9bTableCost (tab : G9BTable) : Nat := g9bMax (fun row => g9bInstrWidth (g9bInstruction row)) tab+1

theorem g9b_fetch_width (tab : G9BTable) (pc : Nat) :
    g9bInstrWidth (g9bFetch tab pc)≤g9bMax (fun row => g9bInstrWidth (g9bInstruction row)) tab := by
  cases he : g6bAt pc tab with
  | none =>
    simp only [g9bFetch,he,Option.getD,g9bInstruction,g9bInstrWidth] <;> exact Nat.zero_le _
  | some row =>
    simpa only [g9bFetch,he,Option.getD] using
      g9b_max_mem (fun row => g9bInstrWidth (g9bInstruction row)) tab row (g6b_at_mem pc tab row he)

theorem g9b_table_bound (tab : G9BTable) : g9bChoiceBound (g9bStep tab) (g9bTableCost tab) := by
  intro c
  have hb := g9b_fetch_width tab c.pc
  cases he : g9bFetch tab c.pc with
  | choose js =>
    rw [he] at hb
    change js.length≤g9bMax (fun row => g9bInstrWidth (g9bInstruction row)) tab at hb
    simp only [g9bStep,he,List.length_map,g9bTableCost]
    exact Nat.succ_le_succ hb
  | halt b => simp only [g9bStep,he]
  | jump j => simp only [g9bStep,he]
  | test a l h => simp only [g9bStep,he]
  | write a j => simp only [g9bStep,he]
  | left j => simp only [g9bStep,he]
  | right j => simp only [g9bStep,he]
  | append b j => simp only [g9bStep,he]
  | clear j => simp only [g9bStep,he]
  | ask l h => simp only [g9bStep,he]


/-! Total finite description parser and an explicit numbering of every
description. Malformed descriptions are mapped to a rejecting table. -/
def g9bPackTokens : List Nat → G6BWord
  | [] => []
  | n::ns => g6cRepeat false n ++ true::g9bPackTokens ns

def g9bReadTokens : Nat → G6BWord → Option (List Nat × G6BWord)
  | 0,w => some ([],w)
  | n+1,w => match g6cUnary w with
    | none => none
    | some (a,rest) => (g9bReadTokens n rest).map (fun p => (a::p.1,p.2))

theorem g9b_tokens_roundtrip : ∀ ns rest,
    g9bReadTokens ns.length (g9bPackTokens ns++rest)=some (ns,rest)
  | [],_ => rfl
  | n::ns,rest => by
    simp only [g9bPackTokens,List.length_cons,List.append_assoc,List.cons_append,g9bReadTokens,
      g6c_unary_roundtrip,g9b_tokens_roundtrip ns rest,Option.map]

def g9bPackRows : G9BTable → G6BWord
  | [] => []
  | row::rows => g6cRepeat false row.length ++ true::(g9bPackTokens row++g9bPackRows rows)

def g9bReadRows : Nat → G6BWord → Option (G9BTable × G6BWord)
  | 0,w => some ([],w)
  | n+1,w => match g6cUnary w with
    | none => none
    | some (a,rest) => match g9bReadTokens a rest with
      | none => none
      | some (row,tail) => (g9bReadRows n tail).map (fun p => (row::p.1,p.2))

theorem g9b_rows_roundtrip : ∀ tab rest,
    g9bReadRows tab.length (g9bPackRows tab++rest)=some (tab,rest)
  | [],_ => rfl
  | row::rows,rest => by
    simp only [g9bPackRows,List.length_cons,List.append_assoc,List.cons_append,g9bReadRows,
      g6c_unary_roundtrip,g9b_tokens_roundtrip row (g9bPackRows rows++rest),g9b_rows_roundtrip rows rest,Option.map]

inductive G9BDescription where
  | table (code : G9BTable) (coeff exponent : Nat)
  | verify (machine coeff exponent : Nat)

def g9bEncodeDesc : G9BDescription → G6BWord
  | .table tab c e => false::(g9bPackTokens [c,e,tab.length]++g9bPackRows tab)
  | .verify i c e => true::g9bPackTokens [i,c,e]

def g9bDecodeDesc : G6BWord → Option G9BDescription
  | [] => none
  | false::w => match g9bReadTokens 3 w with
    | some ([c,e,n],rest) => match g9bReadRows n rest with
      | some (tab,[]) => some (.table tab c e)
      | _ => none
    | _ => none
  | true::w => match g9bReadTokens 3 w with
    | some ([i,c,e],[]) => some (.verify i c e)
    | _ => none

theorem g9b_desc_roundtrip (d : G9BDescription) : g9bDecodeDesc (g9bEncodeDesc d)=some d := by
  cases d with
  | table tab c e =>
    have h := g9b_tokens_roundtrip [c,e,tab.length] (g9bPackRows tab)
    change g9bReadTokens 3 (g9bPackTokens [c,e,tab.length]++g9bPackRows tab)=some ([c,e,tab.length],g9bPackRows tab) at h
    have htab := g9b_rows_roundtrip tab []
    rw [List.append_nil] at htab
    simp only [g9bEncodeDesc,g9bDecodeDesc,h,htab]
  | verify i c e =>
    have h := g9b_tokens_roundtrip [i,c,e] []
    rw [List.append_nil] at h
    change g9bReadTokens 3 (g9bPackTokens [i,c,e])=some ([i,c,e],[]) at h
    simp only [g9bEncodeDesc,g9bDecodeDesc,h]

def g9bWords : Nat → List G6BWord
  | 0 => []
  | n+1 => g9bWords n ++ finiteWords [false,true] n

theorem g9b_word_member (w : G6BWord) : w ∈ finiteWords [false,true] w.length :=
  (finiteWords_mem [false,true] w.length w).mpr ⟨rfl,fun b _ => by cases b <;> simp⟩

theorem g9b_words_length : ∀ n, n≤(g9bWords n).length
  | 0 => Nat.zero_le _
  | n+1 => by
    have h := g9b_words_length n
    have hw := g9b_word_member (g6cRepeat false n)
    rw [g6c_repeat_length] at hw
    obtain ⟨i,hi⟩ := g6b_at_of_mem _ _ hw
    have hb := g6b_at_bound i _ _ hi
    simp only [g9bWords,List.length_append]
    omega

theorem g9b_words_stable (i n : Nat) (w : G6BWord) (h : g6bAt i (g9bWords n)=some w) : ∀ extra,
    g6bAt i (g9bWords (n+extra))=some w
  | 0 => h
  | k+1 => g6b_at_append i _ _ w (g9b_words_stable i n w h k)

def g9bWordAt (i : Nat) : G6BWord := (g6bAt i (g9bWords (i+1))).getD []

theorem g9b_word_index (w : G6BWord) : ∃ i, g9bWordAt i=w := by
  let n := w.length
  obtain ⟨j,hj⟩ := g6b_at_of_mem _ _ (g9b_word_member w)
  let i := (g9bWords n).length+j
  have hni : n≤i := by have h:=g9b_words_length n; dsimp [i] <;> omega
  have h := g6b_at_append_right (g9bWords n) (finiteWords [false,true] n) j w hj
  change g6bAt i (g9bWords (n+1))=some w at h
  have hs := g9b_words_stable i (n+1) w h (i-n)
  rw [show n+1+(i-n)=i+1 by omega] at hs
  refine ⟨i,?_⟩
  simp only [g9bWordAt,hs,Option.getD]

def g9bDescribe (i : Nat) : G9BDescription := (g9bDecodeDesc (g9bWordAt i)).getD (.table [] 0 0)

theorem g9b_numbering (d : G9BDescription) : ∃ i, g9bDescribe i=d := by
  obtain ⟨i,hi⟩ := g9b_word_index (g9bEncodeDesc d)
  exact ⟨i,by simp only [g9bDescribe,hi,g9b_desc_roundtrip,Option.getD]⟩

/-! One universe, not two unrelated programs. Verification descriptors
contain an index of this same universe and an explicit polynomial clock.
They construct the historical GI1 row and then run its exact verifier.
There is no recursive call to the initial function of that index. -/
def g9bPolyClock (c e n : Nat) : Nat := c*(n+1)^e

def g9bVerificationRow (i c e : Nat) (u : G6BWord) : G6BWord :=
  g6cEncode ⟨i,u,g9bPolyClock c e u.length⟩

inductive G9BUniverseState where
  | compiled (tab : G9BTable) (state : G9BCompiled G9BConfig)
  | verifier (state : G9VerifyState)

def g9bMapAction {α β : Type} (f : α → β) : G6BAction α → G6BAction β
  | .halt b => .halt b
  | .step d => .step (f d)
  | .fork l r => .fork (f l) (f r)
  | .ask q l r => .ask q (f l) (f r)

def g9bUniverseStep : G9BUniverseState → G6BAction G9BUniverseState
  | .compiled tab st => g9bMapAction (.compiled tab) (g9bCompileStep (g9bStep tab) st)
  | .verifier st => g9bMapAction .verifier (g9VerifyStep st)

def g9bUniverseTape : G9BUniverseState → Nat
  | .compiled _ st => g9bCompileTape g9bTapeSize st
  | .verifier st => g9VerifyTape st

def g9bUniverseInit (i : Nat) (u : G6BWord) : G9BUniverseState :=
  match g9bDescribe i with
  | .table tab c e => .compiled tab (.run (g9bInit u) (g9bPolyClock c e u.length))
  | .verify j c e => .verifier (g9Verifier.initial 0 (g9bVerificationRow j c e u))

def g9bUniverse : G6CProgram G9BUniverseState := ⟨g9bUniverseStep,g9bUniverseInit,g9bUniverseTape⟩

theorem g9b_map_local {α β : Type} (f : α → β) (s1 : α → G6BAction α) (s2 : β → G6BAction β)
    (t1 : α → Nat) (t2 : β → Nat)
    (hs : ∀ x, s2 (f x)=g9bMapAction f (s1 x)) (ht : ∀ x, t2 (f x)=t1 x)
    (hl : g9bBinaryLocal s1 t1) (x : α) :
    (match s2 (f x) with
    | .halt _ => True
    | .step d => t2 d≤t2 (f x)+1
    | .fork l r => t2 l≤t2 (f x)+1 ∧ t2 r≤t2 (f x)+1
    | .ask q l r => q.length≤t2 (f x) ∧ t2 l≤t2 (f x)+1 ∧ t2 r≤t2 (f x)+1) := by
  rw [hs]
  have h := hl x
  cases he : s1 x <;> simp only [he,g9bMapAction,ht] at h ⊢ <;> exact h

theorem g9b_universe_discipline : g6cDiscipline g9bUniverse := by
  constructor
  · intro i u
    change g9bUniverseTape (g9bUniverseInit i u)=0
    cases h : g9bDescribe i with
    | table tab c e => simp only [g9bUniverseInit,h,g9bUniverseTape,g9bCompileTape,g9bTapeSize,g9bInit,List.length_nil]
    | verify j c e =>
      simp only [g9bUniverseInit,h,g9bUniverseTape]
      exact g9_verifier_discipline.1 0 (g9bVerificationRow j c e u)
  · intro st
    cases st with
    | compiled tab st =>
      exact g9b_map_local (G9BUniverseState.compiled tab) (g9bCompileStep (g9bStep tab)) g9bUniverseStep
        (g9bCompileTape g9bTapeSize) g9bUniverseTape (fun _ => rfl) (fun _ => rfl)
        (g9b_compile_local (g9bStep tab) g9bTapeSize (g9b_tape_local tab)) st
    | verifier st =>
      exact g9b_map_local G9BUniverseState.verifier g9VerifyStep g9bUniverseStep g9VerifyTape g9bUniverseTape
        (fun _ => rfl) (fun _ => rfl) g9_verifier_discipline.2 st

theorem g9b_map_count {α β : Type} (f : α → β) (s1 : α → G6BAction α) (s2 : β → G6BAction β)
    (hs : ∀ x, s2 (f x)=g9bMapAction f (s1 x)) (A : G6BWord → Bool) : ∀ t x,
      g6bCount s2 A t (f x)=g6bCount s1 A t x
  | 0,x => by rw [g6bCount,hs]; cases he : s1 x <;> simp only [g9bMapAction,g6bCount,he]
  | t+1,x => by
    rw [g6bCount,hs]
    cases he : s1 x with
    | halt b => simp only [he,g9bMapAction,g6bCount]
    | step d => simpa only [he,g9bMapAction,g6bCount] using g9b_map_count f s1 s2 hs A t d
    | fork l r => simp only [he,g9bMapAction,g6bCount,g9b_map_count f s1 s2 hs A t l,g9b_map_count f s1 s2 hs A t r]
    | ask q l r => simp only [he,g9bMapAction,g6bCount,g9b_map_count f s1 s2 hs A t l,g9b_map_count f s1 s2 hs A t r]

theorem g9b_table_count (A : G6BWord → Bool) (i : Nat) (tab : G9BTable) (c e : Nat) (u : G6BWord)
    (hi : g9bDescribe i=.table tab c e) (k : Nat) (hk : g9bTableCost tab*g9bPolyClock c e u.length≤k) :
    g6bCount g9bUniverse.step A k (g9bUniverse.initial i u) =
      g9bNativeCount (g9bStep tab) A (g9bPolyClock c e u.length) (g9bInit u) := by
  change g6bCount g9bUniverseStep A k (g9bUniverseInit i u)=_
  rw [g9bUniverseInit,hi]
  have he := g9b_map_count (G9BUniverseState.compiled tab) (g9bCompileStep (g9bStep tab)) g9bUniverseStep
    (fun _ => rfl) A k (.run (g9bInit u) (g9bPolyClock c e u.length))
  rw [he]
  exact g9b_compile_count (g9bStep tab) A (g9bTableCost tab) (by unfold g9bTableCost; omega)
    (g9b_table_bound tab) _ _ k hk

/-- A rank bounds the exact remaining number of actions. Once this bound
has been reached, an additional outer clock cannot change acceptance. -/
theorem g9b_rank_stable {σ : Type} (step : σ → G6BAction σ) (rank : σ → Nat)
    (hr : ∀ x, match step x with
      | .halt _ => rank x=0
      | .step d => rank x=rank d+1
      | .fork l r => rank x=rank l+1 ∧ rank x=rank r+1
      | .ask _ l r => rank x=rank l+1 ∧ rank x=rank r+1)
    (A : G6BWord → Bool) : ∀ k x, rank x≤k →
      g6bCount step A k x=g6bCount step A (rank x) x
  | 0,x,h => by
    have he : rank x=0 := Nat.eq_zero_of_le_zero h
    rw [he]
  | k+1,x,h => by
    have hh := hr x
    cases he : step x with
    | halt b =>
      rw [he] at hh
      simp only [hh,g6bCount,he]
    | step d =>
      rw [he] at hh
      have hd : rank d≤k := by omega
      simp only [hh,g6bCount,he]
      exact g9b_rank_stable step rank hr A k d hd
    | fork l r =>
      rw [he] at hh
      have hl : rank l≤k := by have h1:=hh.1; omega
      have hrr : rank r≤k := by have h2:=hh.2; omega
      have heq : rank r=rank l := by have h1:=hh.1; have h2:=hh.2; omega
      simp only [hh.1,g6bCount,he,g9b_rank_stable step rank hr A k l hl,g9b_rank_stable step rank hr A k r hrr,heq]
    | ask q l r =>
      rw [he] at hh
      have hl : rank l≤k := by have h1:=hh.1; omega
      have hrr : rank r≤k := by have h2:=hh.2; omega
      have heq : rank r=rank l := by have h1:=hh.1; have h2:=hh.2; omega
      simp only [hh.1,g6bCount,he,g9b_rank_stable step rank hr A k l hl,g9b_rank_stable step rank hr A k r hrr,heq]

theorem g9b_verifier_count (A : G6BWord → Bool) (hgi : g7FullGI g9bUniverse A)
    (j i c e : Nat) (hj : g9bDescribe j=.verify i c e) (u : G6BWord) (k : Nat)
    (hk : 2*(g9bVerificationRow i c e u).length+2≤k) :
    g6bCount g9bUniverse.step A k (g9bUniverse.initial j u)=
      g6I (decide (0<g6bCount g9bUniverse.step A (g9bPolyClock c e u.length) (g9bUniverse.initial i u))) := by
  let row := g9bVerificationRow i c e u
  change g6bCount g9bUniverseStep A k (g9bUniverseInit j u)=_
  rw [g9bUniverseInit,hj]
  have he := g9b_map_count G9BUniverseState.verifier g9VerifyStep g9bUniverseStep (fun _ => rfl) A k (g9Verifier.initial 0 row)
  rw [he]
  have hr : g9VerifyRank (g9Verifier.initial 0 row)=2*row.length+2 := by
    change row.length+row.length+2=2*row.length+2
    omega
  have hs := g9b_rank_stable g9VerifyStep g9VerifyRank (by
    intro x
    have h := g9_verifier_rank x
    cases hx : g9VerifyStep x <;> simp only [hx] at h ⊢ <;> exact h)
    A k (g9Verifier.initial 0 row) (by rw [hr]; exact hk)
  rw [hr] at hs
  rw [hs]
  exact g9_encoded_verifier_count g9bUniverse A hgi ⟨i,u,g9bPolyClock c e u.length⟩ 0


/-- A polynomial bound for the verifier, including the unary source clock
and the machine index in its encoded row. -/
theorem g9b_verifier_budget (i c e : Nat) (u : G6BWord) :
    2*(g9bVerificationRow i c e u).length+2 ≤ g9bPolyClock (2*i+4+2*c+6) (e+1) u.length := by
  let n := u.length
  let X := (n+1)^e
  let Y := (n+1)^(e+1)
  have hX : 1≤X := positive_nat_power (n+1) (by omega) e
  have hY : 1≤Y := positive_nat_power (n+1) (by omega) (e+1)
  have he : Y=X*(n+1) := by simp only [Y,X,Nat.pow_succ]
  have hXY : X≤Y := by
    rw [he]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left X (show 1≤n+1 by omega)
  have hnY : n≤Y := by
    have hh : n+1≤X*(n+1) := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (n+1) hX
    rw [he] <;> omega
  have ha : 2*i≤(2*i)*Y := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*i) hY
  have hb := Nat.mul_le_mul_left 4 hnY
  have hc := Nat.mul_le_mul_left (2*c) hXY
  have hd : 6≤6*Y := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 6 hY
  rw [g9bVerificationRow,g6c_encode_length]
  change 2*(i+2*n+c*X+2)+2≤(2*i+4+2*c+6)*Y
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at ha hb hc hd ⊢
  omega

def g9bNP (A : G6BWord → Bool) (L : G6BWord → Prop) : Prop :=
  ∃ i c e : Nat, ∀ u, L u ↔
    0<g6bCount g9bUniverse.step A (g9bPolyClock c e u.length) (g9bUniverse.initial i u)

def g9bUP (A : G6BWord → Bool) (L : G6BWord → Prop) : Prop :=
  ∃ i c e : Nat, ∀ u,
    let k := g6bCount g9bUniverse.step A (g9bPolyClock c e u.length) (g9bUniverse.initial i u)
    (L u ↔ 0<k) ∧ 0≤k ∧ k≤1

/-- The verifier is numbered in the same universe. The output clock is
polynomial in the original input length, not in a new arbitrary parameter. -/
theorem g9b_np_up (A : G6BWord → Bool) (hgi : g7FullGI g9bUniverse A) (L : G6BWord → Prop) :
    g9bNP A L ↔ g9bUP A L := by
  constructor
  · rintro ⟨i,c,e,h⟩
    obtain ⟨j,hj⟩ := g9b_numbering (.verify i c e)
    refine ⟨j,2*i+4+2*c+6,e+1,?_⟩
    intro u
    have he := g9b_verifier_count A hgi j i c e hj u _ (g9b_verifier_budget i c e u)
    change (L u ↔ 0<g6bCount g9bUniverse.step A (g9bPolyClock (2*i+4+2*c+6) (e+1) u.length) (g9bUniverse.initial j u)) ∧
      0≤g6bCount g9bUniverse.step A (g9bPolyClock (2*i+4+2*c+6) (e+1) u.length) (g9bUniverse.initial j u) ∧
      g6bCount g9bUniverse.step A (g9bPolyClock (2*i+4+2*c+6) (e+1) u.length) (g9bUniverse.initial j u)≤1
    rw [he]
    have hu := h u
    by_cases hp : 0<g6bCount g9bUniverse.step A (g9bPolyClock c e u.length) (g9bUniverse.initial i u)
    · rw [decide_eq_true hp]
      change (L u ↔ (0:Int)<1) ∧ 0≤(1:Int) ∧ (1:Int)≤1
      exact ⟨⟨fun _ => by decide,fun _ => hu.mpr hp⟩,by decide,by decide⟩
    · have hb : decide (0<g6bCount g9bUniverse.step A (g9bPolyClock c e u.length) (g9bUniverse.initial i u))=false := by
        cases hh : decide (0<g6bCount g9bUniverse.step A (g9bPolyClock c e u.length) (g9bUniverse.initial i u)) with
        | false => rfl
        | true => exact False.elim (hp (of_decide_eq_true hh))
      rw [hb]
      change (L u ↔ (0:Int)<0) ∧ 0≤(0:Int) ∧ (0:Int)≤1
      exact ⟨⟨fun hL => False.elim (hp (hu.mp hL)),fun h0 => False.elim (by omega)⟩,by decide,by decide⟩
  · rintro ⟨i,c,e,h⟩
    exact ⟨i,c,e,fun u => (h u).1⟩

def g9bTableError (A : G6BWord → Bool) (tab : G9BTable) (c e p m : Nat) : Prop :=
  ¬ ((g9bNativeCount (g9bStep tab) A (g9bPolyClock c e m) (g9bInit (g6cRepeat true m)) %
      (p : Int) ≠ 0) ↔ g6bStringEmpty m A)

theorem g9b_table_errors (A : G6BWord → Bool)
    (h : ∀ task : G7Task, g9Prime task.modulus → ∀ bound, ∃ m, bound≤m ∧ g7Error g9bUniverse task m A) :
    ∀ tab c e p, g9Prime p → ∀ bound, ∃ m, bound≤m ∧ g9bTableError A tab c e p m := by
  intro tab c e p hp bound
  obtain ⟨i,hi⟩ := g9b_numbering (.table tab c e)
  let task : G7Task := ⟨i,p,g9bTableCost tab*c,e⟩
  obtain ⟨m,hm,herr⟩ := h task hp bound
  let u := g6cRepeat true m
  have hk : g9bTableCost tab*g9bPolyClock c e u.length≤g7Clock task m := by
    change g9bTableCost tab*g9bPolyClock c e (g6cRepeat true m).length≤_
    rw [g6c_repeat_length]
    change g9bTableCost tab*(c*(m+1)^e)≤2*m+1+(g9bTableCost tab*c)*(m+1)^e
    simp only [Nat.mul_assoc]
    omega
  have he := g9b_table_count A i tab c e u hi (g7Clock task m) hk
  change ¬ ((g6bCount g9bUniverse.step A (g7Clock task m) (g9bUniverse.initial i u) %
    (p : Int)≠0) ↔ g6bStringEmpty m A) at herr
  rw [he] at herr
  change ¬ ((g9bNativeCount (g9bStep tab) A (g9bPolyClock c e (g6cRepeat true m).length) (g9bInit u) %
    (p : Int)≠0) ↔ g6bStringEmpty m A) at herr
  rw [g6c_repeat_length] at herr
  exact ⟨m,hm,herr⟩

/-- No arbitrary operational program, discipline proof, numerical
certificate, prime checker, or numbering coverage remains as a premise.
The exact quantified source model is the finite tape-table model above. -/
theorem g9b_concrete_separation :
    ∃ A : G6BWord → Bool, g7FullGI g9bUniverse A ∧
      (∀ L : G6BWord → Prop, g9bNP A L ↔ g9bUP A L) ∧
      (∀ tab c e p, g9Prime p → ∀ bound, ∃ m, bound≤m ∧ g9bTableError A tab c e p m) := by
  obtain ⟨A,hgi,h⟩ := g9_simultaneous_prime g9bUniverse g9b_universe_discipline
  exact ⟨A,hgi,g9b_np_up A hgi,g9b_table_errors A h⟩

theorem g9b_concrete_prefix (A : G6BWord → Bool) (cut : Nat) (hgi : g6cGIThrough g9bUniverse A cut) :
    ∃ C : G6BWord → Bool, g7FullGI g9bUniverse C ∧ g7Agree cut A C ∧
      (∀ L : G6BWord → Prop, g9bNP C L ↔ g9bUP C L) ∧
      (∀ tab c e p, g9Prime p → ∀ bound, ∃ m, bound≤m ∧ g9bTableError C tab c e p m) := by
  obtain ⟨C,hC,ha,h⟩ := g9_prime_prefix g9bUniverse g9b_universe_discipline A cut hgi
  exact ⟨C,hC,ha,g9b_np_up C hC,g9b_table_errors C h⟩



/-- Physical binary-string quantifiers, not merely the numeric row indices. -/
theorem g9b_empty_quantifiers (m : Nat) (A : G6BWord → Bool) :
    g6bStringEmpty m A ↔ ∃ x : G6BWord, x.length=m ∧
      ∀ y : G6BWord, y.length=m → A (false::(x++y))=false := by
  constructor
  · rintro ⟨r,hr,h⟩
    refine ⟨g6bBits m r,g6b_bits_length _ _,?_⟩
    intro y hy
    have ha := g6c_value_bound y
    rw [hy] at ha
    have he := h (g6bValue y) ha
    change A (false::(g6bBits m r++g6bBits m (g6bValue y)))=false at he
    have hyy : g6bBits m (g6bValue y)=y := by rw [← hy,g6c_bits_complete]
    rw [hyy] at he
    exact he
  · rintro ⟨x,hx,h⟩
    have hr := g6c_value_bound x
    rw [hx] at hr
    refine ⟨g6bValue x,hr,?_⟩
    intro a ha
    have he := h (g6bBits m a) (g6b_bits_length _ _)
    have hxx : g6bBits m (g6bValue x)=x := by rw [← hx,g6c_bits_complete]
    change A (false::(g6bBits m (g6bValue x)++g6bBits m a))=false
    rw [hxx]
    exact he

def g9bTarget (A : G6BWord → Bool) (u : G6BWord) : Prop :=
  u=g6cRepeat true u.length ∧ g6bStringEmpty u.length A

theorem g9b_target_unary (A : G6BWord → Bool) (m : Nat) :
    g9bTarget A (g6cRepeat true m) ↔ g6bStringEmpty m A := by
  unfold g9bTarget
  rw [g6c_repeat_length]
  exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

def g9bTableMod (A : G6BWord → Bool) (p : Nat) (L : G6BWord → Prop) : Prop :=
  ∃ tab c e, ∀ u, L u ↔
    g9bNativeCount (g9bStep tab) A (g9bPolyClock c e u.length) (g9bInit u) % (p : Int)≠0

theorem g9b_target_outside_table (A : G6BWord → Bool)
    (h : ∀ tab c e p, g9Prime p → ∀ bound, ∃ m, bound≤m ∧ g9bTableError A tab c e p m)
    (p : Nat) (hp : g9Prime p) : ¬ g9bTableMod A p (g9bTarget A) := by
  rintro ⟨tab,c,e,hM⟩
  obtain ⟨m,_,herr⟩ := h tab c e p hp 0
  have he := hM (g6cRepeat true m)
  rw [g9b_target_unary,g6c_repeat_length] at he
  exact herr he.symm

/-- Standard-shaped conclusion for the explicit finite tape model.
The final conventional-machine simulation is audited separately. -/
theorem g9b_language_separation :
    ∃ A : G6BWord → Bool, g7FullGI g9bUniverse A ∧
      (∀ L : G6BWord → Prop, g9bNP A L ↔ g9bUP A L) ∧
      (∀ p, g9Prime p → ¬ g9bTableMod A p (g9bTarget A)) := by
  obtain ⟨A,hgi,hNP,herr⟩ := g9b_concrete_separation
  exact ⟨A,hgi,hNP,fun p hp => g9b_target_outside_table A herr p hp⟩


#print axioms g9b_select_count
#print axioms g9b_compile_count
#print axioms g9b_max_mem
#print axioms g9b_max_le
#print axioms g9b_compile_local
#print axioms g9b_tape_local
#print axioms g9b_fetch_width
#print axioms g9b_table_bound
#print axioms g9b_tokens_roundtrip
#print axioms g9b_rows_roundtrip
#print axioms g9b_desc_roundtrip
#print axioms g9b_word_member
#print axioms g9b_words_length
#print axioms g9b_words_stable
#print axioms g9b_word_index
#print axioms g9b_numbering
#print axioms g9b_map_local
#print axioms g9b_universe_discipline
#print axioms g9b_map_count
#print axioms g9b_table_count
#print axioms g9b_rank_stable
#print axioms g9b_verifier_count
#print axioms g9b_verifier_budget
#print axioms g9b_np_up
#print axioms g9b_table_errors
#print axioms g9b_concrete_separation
#print axioms g9b_concrete_prefix
#print axioms g9b_empty_quantifiers
#print axioms g9b_target_unary
#print axioms g9b_target_outside_table
#print axioms g9b_language_separation

end GlobalSingletonEncoding


/-! G9c: exact semantic transport and the literal Sigma2 predicate.
The ordinary-machine compilation and the deterministic preparation of the
verifier row are documented analytic adapters, with an executable normalized
single-work-tape compiler in this package. The generic transport theorem
makes those two interfaces explicit; it does not silently identify an
arbitrary evaluator with a Turing machine. No uniform variable-index
interpreter or equality of spaces of different numberings is required. -/
namespace GlobalSingletonEncoding

def g9cTableCount (tab : G9BTable) (c e : Nat) (A : G6BWord → Bool) (u : G6BWord) : Int :=
  g9bNativeCount (g9bStep tab) A (g9bPolyClock c e u.length) (g9bInit u)

/-- Every fixed source table has a numbered realization, with the clock
coefficient enlarged by its exact compiled branch bound. -/
theorem g9c_numbered_table (tab : G9BTable) (c e : Nat) :
    ∃ i, g9bDescribe i = .table tab c e ∧
      ∀ A u, g6bCount g9bUniverse.step A
        (g9bPolyClock (g9bTableCost tab*c) e u.length) (g9bUniverse.initial i u) =
        g9cTableCount tab c e A u := by
  obtain ⟨i,hi⟩ := g9b_numbering (.table tab c e)
  refine ⟨i,hi,?_⟩
  intro A u
  exact g9b_table_count A i tab c e u hi _ (by simp only [g9bPolyClock,Nat.mul_assoc,Nat.le_refl])

/-- The exact count of an ordinary verifier that writes this row,
guesses each suffix bit once, queries, and accepts on answer true. -/
def g9cWitnessCount (i c e : Nat) (A : G6BWord → Bool) (u : G6BWord) : Int :=
  let row := g9bVerificationRow i c e u
  g6Sum (fun y => g6I (A (row++y))) (finiteWords [false,true] row.length)

theorem g9c_witness_indicator (A : G6BWord → Bool) (hgi : g7FullGI g9bUniverse A)
    (i c e : Nat) (u : G6BWord) :
    g9cWitnessCount i c e A u = g6I (decide (0<g6bCount g9bUniverse.step A
      (g9bPolyClock c e u.length) (g9bUniverse.initial i u))) := by
  let code : G6CCode := ⟨i,u,g9bPolyClock c e u.length⟩
  have h1 := g9_verifier_count A (g6cEncode code) 0
  have h2 := g9_encoded_verifier_count g9bUniverse A hgi code 0
  exact h1.symm.trans h2

/-- No need to simulate an arbitrary special Verify descriptor. A single
explicit row verifier suffices for every source table. -/
theorem g9c_table_witness (A : G6BWord → Bool) (hgi : g7FullGI g9bUniverse A)
    (tab : G9BTable) (c e : Nat) :
    ∃ i, g9bDescribe i = .table tab c e ∧ ∀ u,
      g9cWitnessCount i (g9bTableCost tab*c) e A u = g6I (decide (0<g9cTableCount tab c e A u)) := by
  obtain ⟨i,hi,hcount⟩ := g9c_numbered_table tab c e
  refine ⟨i,hi,?_⟩
  intro u
  rw [g9c_witness_indicator A hgi i (g9bTableCost tab*c) e u,hcount A u]

/-- Charge the full written row length and the suffix length. For fixed
i,c,e both are polynomial in the original input length. -/
theorem g9c_witness_word_budget (i c e : Nat) (u y : G6BWord)
    (hy : y.length=(g9bVerificationRow i c e u).length) :
    ((g9bVerificationRow i c e u)++y).length+2 ≤
      g9bPolyClock (2*i+4+2*c+6) (e+1) u.length := by
  rw [List.length_append,hy]
  have h := g9b_verifier_budget i c e u
  omega

/-! A deterministic table for the literal target predicate. Its input
is a unary-test flag followed by the actual oracle query; preprocessing
that flag and concatenating the two witnesses is deterministic linear
work on the source triple. The table rejects a false flag, otherwise
copies the remaining input into its query tape and accepts on answer 0. -/
def g9cPredicateTable : G9BTable :=
  [[3,2,8,1],[6,2],[3,0,3,7],[3,1,5,4],[7,6],[8,6],[6,2],[10,9,8],[0],[1]]

def g9cInputSymbols (u : G6BWord) : List Nat := u.map (fun b => if b then 2 else 1)

/-- Exactly four native actions copy one work-tape symbol and advance. -/
theorem g9c_copy_step (A : G6BWord → Bool) (b : Bool) (u : G6BWord) (left : List Nat)
    (q : G6BWord) (k : Nat) :
    g9bNativeCount (g9bStep g9cPredicateTable) A (k+4)
      ⟨2,left,g9cInputSymbols (b::u),q⟩ =
    g9bNativeCount (g9bStep g9cPredicateTable) A k
      ⟨2,(if b then 2 else 1)::left,g9cInputSymbols u,q++[b]⟩ := by
  cases b <;> rfl

/-- At the right end of the input, test blank and ask exactly once. -/
theorem g9c_copy_end (A : G6BWord → Bool) (left : List Nat) (q : G6BWord) (k : Nat) :
    g9bNativeCount (g9bStep g9cPredicateTable) A (k+2) ⟨2,left,[],q⟩ = g6I (!(A q)) := by
  change (if A q then g9bNativeCount (g9bStep g9cPredicateTable) A k ⟨8,left,[],q⟩
    else g9bNativeCount (g9bStep g9cPredicateTable) A k ⟨9,left,[],q⟩) = _
  cases k <;> cases h : A q <;> simp only [g9bNativeCount,g9bStep,g9bFetch,g9bInstruction,
    g9cPredicateTable,g6bAt,Option.getD,g6I,Bool.not_true,Bool.not_false,Bool.false_eq_true,reduceIte]

theorem g9c_copy_count (A : G6BWord → Bool) : ∀ (u : G6BWord) (left : List Nat) (q : G6BWord) (k : Nat),
    4*u.length+2≤k → g9bNativeCount (g9bStep g9cPredicateTable) A k
      ⟨2,left,g9cInputSymbols u,q⟩ = g6I (!(A (q++u)))
  | [],left,q,k,h => by
    have hk : k=(k-2)+2 := by simp only [List.length_nil] at h; omega
    rw [hk]
    simpa only [g9cInputSymbols,List.map,List.append_nil] using g9c_copy_end A left q (k-2)
  | b::u,left,q,k,h => by
    have hk : k=(k-4)+4 := by simp only [List.length_cons] at h; omega
    rw [hk,g9c_copy_step]
    have hi : 4*u.length+2≤k-4 := by simp only [List.length_cons] at h; omega
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      g9c_copy_count A u ((if b then 2 else 1)::left) (q++[b]) (k-4) hi

theorem g9c_flag_true (A : G6BWord → Bool) (q : G6BWord) (k : Nat) :
    g9bNativeCount (g9bStep g9cPredicateTable) A (k+2) (g9bInit (true::q)) =
    g9bNativeCount (g9bStep g9cPredicateTable) A k ⟨2,[2],g9cInputSymbols q,[]⟩ := by rfl

theorem g9c_flag_false (A : G6BWord → Bool) (q : G6BWord) (k : Nat) :
    g9bNativeCount (g9bStep g9cPredicateTable) A (k+1) (g9bInit (false::q)) = 0 := by
  cases k <;> rfl

theorem g9c_predicate_count (A : G6BWord → Bool) (flag : Bool) (q : G6BWord) (k : Nat)
    (hk : 4*q.length+4≤k) :
    g9bNativeCount (g9bStep g9cPredicateTable) A k (g9bInit (flag::q)) = g6I (flag && !(A q)) := by
  cases flag with
  | false =>
    have he : k=(k-1)+1 := by omega
    rw [he,g9c_flag_false]
    rfl
  | true =>
    have he : k=(k-2)+2 := by omega
    rw [he,g9c_flag_true]
    have hi := g9c_copy_count A q [2] [] (k-2) (by omega)
    simpa only [List.nil_append,Bool.true_and] using hi

def g9cRelation (A : G6BWord → Bool) (u x y : G6BWord) : Bool :=
  decide (u=g6cRepeat true u.length) && !(A (false::(x++y)))

def g9cRelationInput (u x y : G6BWord) : G6BWord :=
  decide (u=g6cRepeat true u.length)::false::(x++y)

theorem g9c_relation_table (A : G6BWord → Bool) (u x y : G6BWord) :
    g9cTableCount g9cPredicateTable 4 1 A (g9cRelationInput u x y) = g6I (g9cRelation A u x y) := by
  unfold g9cTableCount g9cRelationInput g9cRelation
  apply g9c_predicate_count
  simp only [g9bPolyClock,Nat.pow_one,List.length_cons]
  omega

theorem g9c_relation_input_bound (u x y : G6BWord) (hx : x.length=u.length) (hy : y.length=u.length) :
    (g9cRelationInput u x y).length = 2*u.length+2 := by
  simp only [g9cRelationInput,List.length_cons,List.length_append,hx,hy]
  omega

/-- Literal two-quantifier normal form, including nonunary rejection.
The predicate is decided by one oracle query and deterministic work. -/
theorem g9c_target_exists_forall (A : G6BWord → Bool) (u : G6BWord) :
    g9bTarget A u ↔ ∃ x : G6BWord, x.length=u.length ∧
      ∀ y : G6BWord, y.length=u.length → g9cRelation A u x y = true := by
  constructor
  · rintro ⟨hu,he⟩
    obtain ⟨x,hx,h⟩ := (g9b_empty_quantifiers u.length A).mp he
    refine ⟨x,hx,?_⟩
    intro y hy
    simp only [g9cRelation,decide_eq_true hu,h y hy,Bool.not_false,Bool.true_and]
  · rintro ⟨x,hx,h⟩
    have hu := (tc2_and_spec _ _).mp (h (g6cRepeat false u.length) (g6c_repeat_length false u.length))
    have hu' : u=g6cRepeat true u.length := of_decide_eq_true hu.1
    refine ⟨hu',(g9b_empty_quantifiers u.length A).mpr ⟨x,hx,?_⟩⟩
    intro y hy
    have hb := (tc2_and_spec _ _).mp (h y hy)
    have hh : !(A (false::(x++y))) = true := hb.2
    cases he : A (false::(x++y)) <;> simp [he] at hh ⊢

/-! Transfer interface for fixed polynomially clocked standard machines.
An index denotes one machine together with its clock, not a variable-code
universal interpreter. These two interface propositions are independently
justified for ordinary Turing machines in the analytic audit. They are not
claimed as compiled Lean facts about an external standard model. -/
def g9cForward {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int) : Prop :=
  ∀ M, ∃ tab : G9BTable, ∃ c e : Nat, ∀ A u, eval M A u = g9cTableCount tab c e A u

def g9cWitnessRealization {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int) : Prop :=
  ∀ i c e : Nat, ∃ M, ∀ A u, eval M A u = g9cWitnessCount i c e A u

def g9cNP {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int)
    (A : G6BWord → Bool) (L : G6BWord → Prop) : Prop :=
  ∃ M, ∀ u, L u ↔ 0<eval M A u

def g9cUP {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int)
    (A : G6BWord → Bool) (L : G6BWord → Prop) : Prop :=
  ∃ M, ∀ u, (L u ↔ 0<eval M A u) ∧ 0≤eval M A u ∧ eval M A u≤1

def g9cMod {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int)
    (A : G6BWord → Bool) (p : Nat) (L : G6BWord → Prop) : Prop :=
  ∃ M, ∀ u, L u ↔ eval M A u % (p : Int)≠0

theorem g9c_np_up_transfer {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int)
    (hf : g9cForward eval) (hv : g9cWitnessRealization eval)
    (A : G6BWord → Bool) (hgi : g7FullGI g9bUniverse A) (L : G6BWord → Prop) :
    g9cNP eval A L ↔ g9cUP eval A L := by
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨tab,c,e,hcount⟩ := hf M
    obtain ⟨i,_,hw⟩ := g9c_table_witness A hgi tab c e
    obtain ⟨V,hV⟩ := hv i (g9bTableCost tab*c) e
    refine ⟨V,?_⟩
    intro u
    rw [hV A u,hw u,← hcount A u]
    have h := hM u
    by_cases hp : 0<eval M A u
    · rw [decide_eq_true hp]
      change (L u ↔ (0:Int)<1) ∧ 0≤(1:Int) ∧ (1:Int)≤1
      exact ⟨⟨fun _ => by decide,fun _ => h.mpr hp⟩,by decide,by decide⟩
    · have hb : decide (0<eval M A u)=false := by
        cases he : decide (0<eval M A u) with
        | false => rfl
        | true => exact False.elim (hp (of_decide_eq_true he))
      rw [hb]
      change (L u ↔ (0:Int)<0) ∧ 0≤(0:Int) ∧ (0:Int)≤1
      exact ⟨⟨fun hL => False.elim (hp (h.mp hL)),fun h0 => False.elim (by omega)⟩,by decide,by decide⟩
  · rintro ⟨M,hM⟩
    exact ⟨M,fun u => (hM u).1⟩

theorem g9c_mod_transfer {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int)
    (hf : g9cForward eval) (A : G6BWord → Bool) (p : Nat) (L : G6BWord → Prop) :
    g9cMod eval A p L → g9bTableMod A p L := by
  rintro ⟨M,hM⟩
  obtain ⟨tab,c,e,hcount⟩ := hf M
  refine ⟨tab,c,e,?_⟩
  intro u
  have h := hM u
  rw [hcount A u] at h
  exact h

theorem g9c_arbitrarily_late {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int)
    (hf : g9cForward eval) (A : G6BWord → Bool)
    (herr : ∀ tab c e p, g9Prime p → ∀ bound, ∃ m, bound≤m ∧ g9bTableError A tab c e p m)
    (M : α) (p : Nat) (hp : g9Prime p) (bound : Nat) :
    ∃ m, bound≤m ∧ ¬ ((eval M A (g6cRepeat true m) % (p : Int)≠0) ↔ g9bTarget A (g6cRepeat true m)) := by
  obtain ⟨tab,c,e,hcount⟩ := hf M
  obtain ⟨m,hm,he⟩ := herr tab c e p hp bound
  refine ⟨m,hm,?_⟩
  rw [hcount A (g6cRepeat true m),g9b_target_unary]
  unfold g9cTableCount
  rw [g6c_repeat_length]
  exact he

/-- Standard-shaped transfer: only fixed-machine counted compilation and
the explicit row verifier realization are external semantic interfaces. -/
theorem g9c_language_transfer {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int)
    (hf : g9cForward eval) (hv : g9cWitnessRealization eval) :
    ∃ A : G6BWord → Bool, g7FullGI g9bUniverse A ∧
      (∀ L : G6BWord → Prop, g9cNP eval A L ↔ g9cUP eval A L) ∧
      (∀ u, g9bTarget A u ↔ ∃ x : G6BWord, x.length=u.length ∧
        ∀ y : G6BWord, y.length=u.length → g9cRelation A u x y=true) ∧
      (∀ p, g9Prime p → ¬ g9cMod eval A p (g9bTarget A)) := by
  obtain ⟨A,hgi,_,herr⟩ := g9b_language_separation
  exact ⟨A,hgi,g9c_np_up_transfer eval hf hv A hgi,g9c_target_exists_forall A,
    fun p hp he => herr p hp (g9c_mod_transfer eval hf A p _ he)⟩

theorem g9c_prefix_transfer {α : Type} (eval : α → (G6BWord → Bool) → G6BWord → Int)
    (hf : g9cForward eval) (hv : g9cWitnessRealization eval) (A : G6BWord → Bool) (cut : Nat)
    (hgi : g6cGIThrough g9bUniverse A cut) :
    ∃ C : G6BWord → Bool, g7FullGI g9bUniverse C ∧ g7Agree cut A C ∧
      (∀ L : G6BWord → Prop, g9cNP eval C L ↔ g9cUP eval C L) ∧
      (∀ M p, g9Prime p → ∀ bound, ∃ m, bound≤m ∧
        ¬ ((eval M C (g6cRepeat true m) % (p : Int)≠0) ↔ g9bTarget C (g6cRepeat true m))) := by
  obtain ⟨C,hC,ha,_,herr⟩ := g9b_concrete_prefix A cut hgi
  exact ⟨C,hC,ha,g9c_np_up_transfer eval hf hv C hC,g9c_arbitrarily_late eval hf C herr⟩

#print axioms g9c_numbered_table
#print axioms g9c_witness_indicator
#print axioms g9c_table_witness
#print axioms g9c_witness_word_budget
#print axioms g9c_copy_step
#print axioms g9c_copy_end
#print axioms g9c_copy_count
#print axioms g9c_flag_true
#print axioms g9c_flag_false
#print axioms g9c_predicate_count
#print axioms g9c_relation_table
#print axioms g9c_relation_input_bound
#print axioms g9c_target_exists_forall
#print axioms g9c_np_up_transfer
#print axioms g9c_mod_transfer
#print axioms g9c_arbitrarily_late
#print axioms g9c_language_transfer
#print axioms g9c_prefix_transfer

end GlobalSingletonEncoding
