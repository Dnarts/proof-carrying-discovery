# Cycle 18 — G9c: fixed-machine semantic transfer

## 0. Evidence and claim boundary

Input: `RS_Parallel_Cycle_17_G9b_LINUX_VERIFIED.zip`, SHA-256
`765bf3f0263045acad368cb4ffa921537c49727cd18f67f58c0bdc71724c9481`.
The archive CRC, all 23 direct manifest entries, the source/log hashes,
1,075 distinct cumulative axiom reports (63 with none, 365 propext,
647 propext and Quot.sound), six extra controls and two numbering
contrast reports were inspected. Its exact archive and cumulative source
are preserved. These are checks of the received certificate, not a
fresh Lean execution. The new 18 theorem contracts are candidates.
The standard machine normalization below is an explicit mathematical
simulation argument, not a Lean-verified conventional-machine library.
The executable compiler covers the normalized one-work-tape submodel.
Independent tests are finite checks. No independent scientific peer
review of the complete result has occurred.

## 1. The exact semantic theorem required

G9b proves existence of one oracle A in the *concrete* GI1 space of
`g9bUniverse`. Every finite source table with a clock c(n+1)^e fails to
decide the unary empty-row language modulo every prime, on arbitrarily
large unary inputs. The indexed operational NP/UP classes coincide.

The standard interpretation needs less than equivalence of the whole
indexed universe with a conventional universal machine. Let S range
over fixed conventional nondeterministic oracle machines equipped with
explicit polynomial clocks. Write C_S(A,u) for the number of accepting
computations within that clock. Such clocks can enforce polynomial
running time on all oracles even if the unclocked machine had a time
bound only relative to a particular A. They reject nonhalting branches
when the clock expires and recognize a halt at the endpoint. All
standard relative NP, UP and Mod_pP languages have representatives of
this kind, by truncating at a sufficiently large polynomial bound.

The two sufficient interfaces, stated in Lean as `g9cForward` and
`g9cWitnessRealization`, are:

(F) For every fixed S there are a finite G9b table Q and constants c,e
such that for all oracles A and inputs u, exactly

    C_S(A,u) = NativeCount(Q,A,c(|u|+1)^e,u).

(V) For every fixed triple i,c,e there is an ordinary polynomial-time
nondeterministic machine V_i,c,e such that for every A,u its count is

    sum_{y in {0,1}^r} A(row || y),
    row = encode(i,u,c(|u|+1)^e), r = |row|.

No assumption about a uniformly polynomial variable-index interpreter
occurs. These interfaces need not involve the same compiler in both
directions, and (V) is only a particular verifier, not all `Verify`
descriptors or all externally cut off universe states.

The next sections prove (F) and (V) analytically for the ordinary
fixed-machine model, and the new Lean module checks their exact logical
composition with G9b. The interface proofs themselves are not claimed
to have been formalized in Lean.

## 2. Count-preserving normalization of an ordinary clocked machine

Fix a conventional finite-control nondeterministic oracle Turing
machine S, with a fixed finite number k of work tapes, a finite alphabet,
input u, and clock t(n), n=|u|. The query tape begins empty and is written
in ordinary machine time. We allow ordinary editable query tapes and
explicit oracle-answer transitions. Conventional minor variations (read
only input, one-sided tapes, reset of query tape on query) can be
implemented by deterministic boundary/reset operations; use the same
query word and the same oracle answer. Each nondeterministic transition
occurrence is a separate alternative. If a source convention uses a set
of distinct transitions, enumerate each element of that set once. No
new multiplicity is introduced by the translation.

### 2.1 One-tape deterministic representation

Use a single work tape whose finite alphabet contains symbols for
source tape cells, head marks, segment delimiters, temporary scan marks,
and fuel marks. Represent the tapes in fixed order as finite delimited
segments; each contains the input or visited interval and a unique head
mark. A blank may be added at either boundary when the simulated head
first crosses it. Initial placement of the input and all delimiters is
performed by a deterministic scan/copy routine, starting from the raw
binary input (symbols 1 and 2, blank 0). Blank padding is permitted.
The representation remains a finite word of length O_S(n+t(n)+1),
including a unary remaining-fuel counter of length at most t(n). The
constant depends on the fixed number of tapes and finite machine, not
on u or the oracle. If the source query tape has its own head/editing
operations, keep it as another such segment. No query is performed
while the encoded contents are being edited.

At each macro boundary the simulator carries the source control state
in finite control. It first recognizes a halt, exactly as the source
bounded semantics. If nonhalting and no remaining fuel, it rejects.
Otherwise it reads the head-marked symbols of all segments by deterministic
scans. The finite tuple of these symbols and the source control state
selects a finite list of possible source transitions. This tuple fits
in finite control because S is fixed. Make exactly one nondeterministic
choice among the occurrences in that list. An empty list rejects.
Keep the chosen transition in finite control; all subsequent scans,
symbol replacements, head-mark moves and insertion of a boundary blank
are deterministic. Inserting a cell is implemented by shifting the
finite remaining suffix, using the finite alphabet and delimiters.
Decrement the source fuel exactly once and return to the next macro
boundary. There is no guessing of head positions or of a simulated tape.

For a query, deterministically clear the simulator's real query tape,
scan the represented source query word in its original order, append
its bits to the real tape, ask the oracle once, and take the successor
specified by the answer. If source query resets its tape, deterministically
perform the corresponding reset in the encoded representation. This
handles editable source query tapes even though the G9b physical query
interface is append/clear/ask. No source answer is inferred by the
simulator, and no extra oracle-dependent choice is added. Queries have
length at most polynomial in n, because writing the source query
symbols costs steps (even allowing a copied input prefix gives length
O_S(n+t(n))). The literal oracle word is preserved.

For the original clock t(n)=c0(n+1)^e0, construct a unary fuel segment
deterministically by nested loops over n+1 slots, with e0 fixed and c0
constant. The e0 loop counters can be represented by marked positions
in fixed extra segments/tracks; the number of output fuel tokens is
exactly c0(n+1)^e0. If a more general polynomial clock is used, compute
it deterministically and write the unary counter. This preparation has
polynomial cost, even at n=0, and is charged to the simulator's outer
clock. Thus the analytic reduction does not rely on a free, uncharged
initialization of a variable-size row or a variable machine index.

The deterministic scans, insertion, copying and counter maintenance
can be implemented by a finite list of ordinary one-tape transitions:
reading a finite symbol, writing it, moving left/right or staying, and
jumping to a control state. Finite alphabet cases are enumerated in
finite control. All the routines above are bounded scans between
known delimiters, finite-symbol replacements or nested counted loops;
they terminate independent of the oracle. For a sufficiently generous
bound, a scan/copy/shift routine on a representation of length L costs
O_S(L^2) or less per source action; the unary preparation takes at most
O_S((n+t+1)^3) operations by the same scanning implementation. Hence
one can bound the entire normalized computation by

    K_S (n+t(n)+1)^4

for an S-dependent constant K_S, uniformly in the oracle and the source
path. Exact exponents are immaterial; the clock is explicitly polynomial.
Enlarging this bound to a monomial t'(n)=c'(n+1)^e' is legitimate because
**the normalized machine already enforces the original source timeout**.
The larger simulator budget cannot create an accepting continuation
past that timeout. This is essential for bounded semantics.

### 2.2 Accepting path bijection

The initial representation is deterministic. At each macro boundary,
the decoded configuration is exactly the current source configuration,
with the same remaining source fuel. On a nondeterministic transition
there is one simulator alternative for each original list occurrence;
the subsequent simulation is uniquely determined by that alternative
and the oracle. On a query the word and answer are identical. This
invariant follows by induction on the original remaining fuel, including
the zero case: a source halt at the endpoint is accepted/rejected as
specified, a nonhalt at the endpoint rejects. Therefore, recording the
occurrence selected at each source transition gives a bijection between
accepting source paths and accepting normalized paths. Equal successor
configurations from two different occurrences do not merge paths.
Deterministic preparation, scans, and rejecting branches do not add
accepting paths. This is a proof of equality of integer counts, not
merely equality of positive-count predicates.

## 3. Concrete normalized machine to G9b table

The executable `normalized_compiler.py` implements the next adapter.
Its source has one work tape, the finite alphabet including 0,1,2,
explicit halt states, and a finite list of transition occurrences for
each control state/read symbol. A command is a write+move (or stay),
jump, append, clear, or ask with two answer-dependent destinations.
One normalized tick chooses and executes one occurrence. This language
can express the deterministic and nondeterministic routines in Section
2; deterministic transitions are singleton alternatives. A normalized
halt is an explicit control state, not a symbol-dependent read whose
recognition itself consumes uncharged time. Invalid/empty alternatives
reject. Arbitrary conventional halting conventions can be normalized
with explicit halt states while the original cutoff is retained.

The compiler assigns each control state a macro entry in a real G9b
instruction table. A finite sequence of symbol tests dispatches to
the list of occurrences. One `Choose` instruction contains the list of
fresh branch block addresses, with no deduplication. A write-and-move
command is one write and optionally one head move; every other command
uses a single native instruction. Each resulting branch is padded with
deterministic jumps to the next macro entry. If the source alphabet
has s symbols, choose constant B=s+3; at most s tests, one choice, and
two operation instructions are needed. The pad is B minus the number
of actions already used. For an ask both answer destinations are
padded separately. A rejecting exceptional path may stop early.
Source explicit halt states are native halt instructions; source
invalid destinations become rejecting halt entries.

The table is finite (all loops in its assembly are over fixed finite
source data). Its first instruction is the entry of source state 0.
Each successful source macro action takes exactly B native actions and
has exactly one native continuation per source choice occurrence,
with exactly the same work tape and query tape. For a native two-stack
representation, interpreting the stacks as the infinite tape at the
current head proves that write, left and right are the corresponding
ordinary tape operations, including blank extension. Induction on the
normalized clock t' gives, for all oracles and inputs,

    NativeCount(compile_table(S'),A,B*t',u) = Count(S',A,t',u).

Base case: at zero fuel only a halt at the source macro entry can
accept. Induction step: the first macro block is complete because it
has B actions available; its count is the sum over the actual source
transition occurrences, with exactly the same selected oracle branch
and remaining (B*t') native budget. Early rejecting blocks contribute
zero. This proves the claim for arbitrary t', not only for examples.

**Exact time versus extra time.** This executable compiler is
synchronous: its statement is at B*t', not at all clocks greater
than B*t'. An extra clock can permit an additional source action when
an arbitrary normalized computation was truncated. The tests contain
that negative control. Section 2's timeout routine handles the original
source cutoff, and the independently verified G9b binary compiler
`g9b_compile_count` retains the native cutoff when the table itself is
embedded into the indexed universe. These are distinct mechanisms.
For a polynomial monomial normalized clock c'(n+1)^e', the exact native
clock B*c'(n+1)^e' is again a monomial. Thus combining Sections 2 and 3
proves (F), with equality for all oracles and all words, using only a
fixed compiler for each S. This part is an analytic proof accompanied
by executable reference tests, not a proof term of a general standard
Turing-machine compiler in Lean.

## 4. Direct conventional verifier and its charged clock

For fixed i,c,e and input u, deterministically construct the literal
row x=encode(i,u,c(n+1)^e)=0^i1 0^n1 u 1^{c(n+1)^e}. Its length is

    r = i+2n+c(n+1)^e+2.

Writing the row, including the unary clock, requires polynomial time
for fixed i,c,e. A deterministic unary-counter routine, as in Section
2, also records r; its cost is part of the ordinary machine's time, not
an operation omitted from the time bound. Now guess exactly r bits,
one binary choice per bit, append them as suffix y, ask the oracle at
xy, and halt accepting iff the answer is 1. There is exactly one path
per y. In every oracle the number of accepting paths is precisely
sum_{|y|=r} A(xy), including oracles not satisfying GI1. The input word,
row and length counter all have polynomial length, and deterministic
bookkeeping adds at most polynomial overhead. This proves (V).
The formula 2r+2 is the previous **operational** verifier's action
budget, not an assertion that a standard tape machine can prepare
its row and maintain counters at exactly this cost. The standard
verifier only needs some fixed polynomial bound.

The index i may be enormous; it is a finite constant chosen once for
the fixed compiled table and clock, not decoded during the verifier's
computation. Neither the uniform complexity of `g9bDescribe` nor the
uniform complexity of its bounded-acceptance language is used.

## 5. Composition in the same oracle

Let A be the oracle given by the verified `g9b_language_separation`.
Fix any conventional NP^A language L represented by a clocked S.
Use (F) to obtain table Q and clock c(n+1)^e. Let B_Q be
`g9bTableCost Q`. The historical numbering supplies a fixed index i
with descriptor `table Q c e`. The exact historical `g9b_table_count`
then gives equality at operational clock B_Q*c(n+1)^e. Therefore the
GI1 row to query is **encode(i,u,B_Q*c(n+1)^e)**, not a row encoding
an unrelated conventional machine number, and not a row with the
unscaled clock. By GI1 there is exactly one accepting suffix iff
C_S(A,u)>0, and none otherwise. Use (V) with i,B_Q*c,e. Its ordinary
machine decides L with at most one accepting computation. Hence
NP^A subset UP^A, and UP^A subset NP^A by forgetting uniqueness.

Suppose an ordinary polynomial-clock Mod_pP^A machine decided the
same unary target language, for any fixed prime p. By (F), its exact
counts agree on all inputs with a native table at a polynomial clock.
This would be a G9b table decider for the target, contradicting the
verified separation. In fact the arbitrarily-late unary errors of
that table transfer pointwise to the original machine. No equality of
GI1 spaces of different numberings has entered this argument.

The target really is in Sigma_2^{P,A}: for n=|u|,

    L^A(u) iff exists x in {0,1}^n forall y in {0,1}^n
               [u=1^n and A(0||x||y)=0].

The deterministic predicate checks the unary flag in linear time and
forms one literal query of length 2n+1. The new actual G9b table
`g9cPredicateTable` receives the flag followed by the query, rejects a
false flag, otherwise copies each bit in four microactions, tests blank
and asks once; it accepts on oracle answer 0. The proposed Lean
`g9c_relation_table` checks the exact count with a linear clock. The
preprocessing flag and concatenation are ordinary deterministic
polynomial work, not assumed oracle information. Both witness domains
are nonempty even for n=0, so the quantified expression rejects every
non-unary input. This is the explicit conventional Sigma_2 predicate,
not a redefinition of Sigma_2 by the empty-row language.

Combining the preceding arguments gives, at the level of the analytic
standard-model interpretation of the verified G9b result,

    exists A: NP^A=UP^A and
    L^A in Sigma_2^{P,A} \ union_{p prime} Mod_pP^A.

`g9c_language_transfer` expresses the exact logical composition in
Lean under the two semantic interfaces (F),(V). It also proves the
literal two-quantifier formula. `g9c_prefix_transfer` retains every
compatible finite prefix of the *concrete* GI1 space and the stronger
arbitrarily-late errors. The new Lean proof terms still need fresh
compilation. The standard-model realization of the interfaces remains
analytic, as proved above; they are not hidden kernel assumptions
about which arbitrary programs are standard machines.

## 6. Density, numbering, and manuscript correction

In the concrete GI1 space of G9b, each standard machine/modulus error
set is relatively open: a finite clocked computation and the target
predicate at a fixed input inspect finitely many oracle bits. The union
over all unary input sizes above a fixed bound is open. There are
countably many finite standard machine descriptions, clocks, prime
moduli and bounds. `g9b_concrete_prefix`, with the exact transfers
above, gives an oracle with all the errors inside every nonempty
compatible basic cylinder. Their countable intersection is therefore a
dense G_delta in this concrete space (density already follows from the
prefix construction; Baire can also be used). The set of separating
oracles without the stronger arbitrarily-late stipulation is likewise
a dense G_delta, by the open "at least one input error" formulation.
There is no probability-one assertion.

A standard effective machine numbering different from `g9bUniverse`
may yield different bounded acceptance predicates on the same row.
As the supplied two-lemma numbering control proves, contradictory
acceptance at a row forces incompatible GI1 bits. Do not identify the
two GI1 spaces. Existence of a standard separating oracle does not
need this identification: the concrete space is a sufficient witness.
The statement of density must explicitly name that concrete space.
The original draft's assertion that the bounded language of the chosen
numbering is uniformly NP-complete is not established for this specific
initializer/decoder. The fixed-machine reduction and direct verifier
argument replace that assertion for the main existence result. If
uniform NP-completeness of a new numbering or density for an externally
fixed numbering is wanted, it requires a separate uniform charged
interpreter construction and a new GI1 analysis.

## 7. Final audit boundaries

* G9b's 1075-theorem kernel is verified from the supplied Linux receipt.
  G9c is a new 18-contract candidate, not a fresh Lean certificate.
* The precise conventional-machine transfer is mathematical/analytic.
  It does not claim a kernel-certified general multitape compiler.
  The executable normalized single-tape compiler is a concrete part
  of the forward construction and has independent counted tests.
* The main existence theorem and density in the explicitly constructed
  GI1 space follow if the analytic adapter proof is accepted. The
  independent expert review and literature/novelty audit are still
  separate obligations. Section 7 of the old draft, about algebraic
  oracle access and randomness, needs its own consequence audit; it
  must not be described as certified by G9c.
* This does not prove unrelativized P vs NP, unrelativized NP=UP, an
  infinite PH under NP=UP, or an unrestricted algebrization barrier
  bypass. The result distinguishes one fixed-prime counting regime
  from the second existential level in a constructed oracle world.
* The original manuscript and public repositories remain unchanged.
