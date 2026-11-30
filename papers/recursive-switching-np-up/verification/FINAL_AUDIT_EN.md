# Cycle 19 — G10 pre-submission audit

**Status:** release audit after G9c, not a new Lean module, not independent scientific peer review.  
**Decision:** retain the verified kernel; revise the working manuscript before submission.  
**Basis:** `RS_Parallel_Cycle_18_G9c_LINUX_VERIFIED.zip` (SHA-256 `c1f8fe480017a9cd6c3ebd235490f4fe2c4b9868dbaeaa03bba4fe4dfdca04c4`); local English v5 TeX draft (`recursive_switching_np_up_en_v5_draft.tex`, exact hash in `AUDIT_EVIDENCE.json`); earlier analytic audits preserved in the nested archives. No repository, Zenodo record or manuscript file was modified.

## 1. Evidence integrity and accepted result

The delivered archive has a valid CRC, 25 matching direct manifest records (11 fixed, 5 run, 9 evidence), and a combined source byte-identical to the preserved G9b source plus the separator and G9c extension. The nested G9b ZIP has its previously accepted SHA-256. All 1,075 inherited axiom dependency sets agree with the prior log (normalizing only private module-generated names). The new extension's declaration and definition manifests match. The original candidate archive was also available locally: the G9c extension differs only by the removal of the unused `h` argument from `simp` in `g9c_copy_end`. No model or theorem statement differs.

The supplied Linux log has 1,093 unique reports: 63 without axioms, 371 with `propext`, 659 with `propext` and `Quot.sound`. It reports no warnings or errors. The supplied receipt records 28 Python suites and six independent Lean controls. No new Lean run was performed here.

There are two different levels of conclusion:

- `g9b_language_separation` (line 19174 of the verified source) is an unconditional existence theorem in the **specified finite-description operational universe**, with equality of its indexed NP/UP language classes and exclusion of the same target from every prime-modular table class. No numerical, switching, probability, primality-admission, or oracle-choice hypothesis remains in that theorem.
- `g9c_language_transfer` (line 19454) is a **conditional semantic transport theorem** for an external counted evaluator, with exactly two explicit semantic interfaces, `g9cForward` and `g9cWitnessRealization`. `g9c_prefix_transfer` (line 19465) preserves arbitrary compatible prefixes and gives arbitrarily late errors. The conventional-model proof of the interfaces is analytic. The final standard-class conclusion is therefore a mathematical theorem supported by a substantial verified kernel and explicit analytic adapters, not an axiom-free, end-to-end Lean formalization of standard complexity theory.

The new finite tests in `test_consequence_controls.py` check small arithmetic cases of the algebraic identities and affine isolation described below. They are not evaluations of Lean proofs, large separating oracles, or evidence of novelty.

## 2. Final theorem to state

Fix the concrete enumeration underlying `g9bUniverse`, including its `Table` and `Verify` descriptions, and denote its GI1 space by X*. The latter consists of all binary-string oracles A such that, for every nonempty row word x,

    sum_{|y|=|x|} A(xy) = K*^A(x) in {0,1},

where K*^A(x) is positivity of the operational accepting count for the decoded row and its encoded clock, or 0 for an invalid code.

Define the actual target language for every oracle, without assuming singleton rows at all odd lengths:

    L_A = { 1^m : exists u in {0,1}^m forall v in {0,1}^m, A(0uv)=0 }.

For standard polynomial-clock oracle Turing machines (with the analytic adapters in §3), there exists A in X* with

    NP^A = UP^A,
    L_A in Sigma_2^{P,A} \ union_{p prime} Mod_p P^A.

For every compatible finite prefix there is such an extension on which every fixed polynomial-clock modular machine, at every fixed prime modulus, makes errors on arbitrarily large unary inputs. These assertions concern one and the same oracle, not a separate oracle for each modulus.

The separating set is a dense G_delta **relative to X***. No equality of X* with the GI1 space of an externally fixed machine numbering is asserted.

This is the principal claim for the revised manuscript. It is a relativized existence/separation theorem. It does not resolve unrelativized P vs NP, NP vs UP, or whether NP=UP is compatible with an infinite polynomial hierarchy. Prime-specific modular separation does not imply a separation from an algorithm allowed to combine a fixed finite list of different characteristics; the claim quantifies over each fixed prime individually.

## 3. Semantic transport audit

### Forward (F): fixed conventional machine to finite table

Take any fixed conventional nondeterministic oracle Turing machine, with a polynomial clock charged on every path, an initially empty query tape, and the usual finite alphabet and fixed number of tapes. The G9c analytic construction encodes all visited tape intervals as delimited segments on one tape, preserving a unique head mark and the source state. It initializes the representation and unary fuel by deterministic polynomial-time loops. Every original transition occurrence gives one choice at a macro boundary; everything after that choice until the next boundary is deterministic. A query is assembled from the represented query word in order, sent exactly once, and takes the original oracle-dependent successor. The source remaining fuel is decremented once per simulated action. A halted configuration is recognized at zero fuel; a nonhalting configuration at zero rejects.

This gives an accepting-path bijection, not just equality of languages. Coincident successor configurations retain multiplicity. All represented segments and fuel have size O_S(n+t(n)+1); bounded deterministic scans/shifts/copies and initialization cost at most a sufficiently generous polynomial (the G9c audit uses K_S(n+t(n)+1)^4). Consequently the normalized machine can be assigned a monomial clock c'(n+1)^e' without changing its count, because the original cutoff is enforced internally.

The normalized compiler in the archive produces a finite G9b table, with fixed B=|Gamma|+3 native actions per successful nonhalting normalized macrostep. The symbol dispatch takes at most |Gamma| tests, the explicit Choose contributes one action, the operation at most two actions, and the rest are deterministic jumps. A source halt has an explicit native halt entry. Thus induction at macro boundaries gives exact count equality at B*t'. Extra native ticks are not harmless for an arbitrary truncated normalized computation; they are harmless for this internally clocked standard-machine simulation. G9b's separate compiler then embeds the table while retaining its own native clock. These two clock guarantees must not be conflated.

The normalized one-tape compiler is executable Python; the above standard multitape normalization and its implementation argument are analytic. There is no claim that a general conventional-machine compiler is formalized in Lean.

### Reverse (V): realize only the required suffix verifier

For a fixed compiled table Q, select a fixed index i with descriptor `table Q c e`. By `g9c_numbered_table` and `g9b_table_count`, the **correct operational row clock** is g9bTableCost(Q) * c (n+1)^e. Write the row with this clock, not the unscaled native clock and not an unrelated index. The index is a finite constant of the verifier.

For any fixed i,c,e, a standard deterministic preparation routine writes `encode(i,u,c(n+1)^e)` and records its length r. The routine takes polynomial time, including unary-clock generation. Guess exactly r bits, append them, query A on the row plus suffix, and accept iff the answer is 1. There is one path per suffix and hence exact count sum_y A(row||y). This is the required ordinary polynomial-time verifier (V). The previous exact `2r+2` operational-action count does not include standard-tape initialization and must not be stated as the ordinary verifier's exact time.

By GI1 and (F), this count is the 0/1 indicator of acceptance of the original standard NP machine. This proves NP^A ⊆ UP^A; the opposite inclusion is trivial. By (F), a standard Mod_p decider would give a table Mod_p decider with the same counts for all inputs, contradicting the verified result. G9c verifies this logical composition.

There is no need for a uniformly polynomial variable-index interpreter or for proving that every special `Verify` description has a polynomial-time conventional implementation. In particular do not assert that the concrete K* is uniformly NP-complete (membership in NP is not established by these fixed-index interfaces). Fixed-index reductions to K* and direct suffix verification suffice.

### Sigma_2 membership

For n=|u| use

    L_A(u) iff exists x of length n forall y of length n
                      (u=1^n and A(0xy)=0).

The matrix predicate is deterministic polynomial time with one oracle call. The verified `g9c_target_exists_forall` proves the literal equivalence including nonunary inputs and n=0. `g9c_relation_table` proves the count for the actual copy-and-query table on the prepared flag/query string, with linear native clock. Preparation of the unary flag and concatenation is ordinary deterministic polynomial work. This supplies the standard Sigma_2 interpretation analytically; there is no external Lean library of the standard PH classes used by G9c.

## 4. Density and the hierarchy consequences

The exact model-specific GI1 constraint at row x depends only on finitely many bits of length <=2|x|, since all decoded queries are shorter than |x|. Thus X* is closed in Cantor space. It is nonempty by canonical completion. For each fixed machine M, prime p and input-size bound b, let U(M,p,b) contain the compatible oracles with a disagreement on some 1^m, m>=b. It is relatively open: the clocked computation and the target on a fixed input read a finite window. The `g9c_prefix_transfer` theorem and analytic adapters give a member of the intersection of all U(M,p,b) in every nonempty basic cylinder in X*. Hence that intersection is dense and G_delta. The density follows directly from the stronger prefix theorem; no formalization of the abstract Baire category theorem is required.

The weaker set S of oracles for which L_A is outside every fixed-prime class is itself G_delta: intersect, over countably many machines and primes, the open sets of at least one input disagreement. S contains the dense stronger set. In the usual standard model the stronger and weaker properties are equivalent, since a machine correct on all sufficiently long unary inputs could be repaired by a finite table of exceptional unary inputs and a deterministic nonunary rejection guard. This repair is relative to a fixed A and preserves polynomial time. No probability-one statement follows.

For each fixed prime p, NP^A=UP^A implies NP^A⊆Mod_p P^A by counting zero or one. The closure in §5 implies Delta_2^{P,A}=P^{NP^A,A}⊆Mod_p P^A. Thus the theorem gives strict Delta_2^{P,A}⊊Sigma_2^{P,A} (and also P^A≠NP^A and NP^A≠coNP^A by the usual relativized collapse implications). This is a genuine strengthening of a first-level noncollapse, but it does not imply Sigma_2^{P,A}≠Pi_2^{P,A} or an infinite PH.

## 5. Revised algebraic consequences (analytic)

These proofs are independent of new Lean modules. Define the access model explicitly rather than identify it with every version of algebrization.

For each m and each specified finite field F, the oracle supplies the unique multilinear extension

    Atilde_F(z) = sum_{x in {0,1}^m} A(x) prod_j (z_j if x_j=1 else 1-z_j).

Require polynomial-size descriptions of the fields, bases and query coordinates, and uniformly polynomial-time field arithmetic in those descriptions. Fixed-characteristic access permits all such extension fields of one fixed prime p. Multi-characteristic access permits a polynomial-time machine to choose different explicitly represented fields across its queries, in particular polynomially many small odd prime fields. Boolean access to A is included by evaluation at Boolean points. The following results concern multilinear extensions, not arbitrary higher-degree extensions.

### 5.1 Fixed-characteristic upper bound

For each output basis coordinate of Atilde over F_{p^k}, the coordinate is a sum of terms A(x)*w(x) modulo p, where w(x) is a computable residue in [0,p-1]. A nondeterministic machine guesses x, computes w(x), queries A(x), and creates exactly w(x) accepting paths if the answer is 1. This represents the coordinate as a #P^A count modulo p. Test each residue by a shifted nonzero-count test (adding a constant residue). For fixed p this uses at most p-1 tests per coordinate; k and the number of output bits are polynomially bounded.

For completeness, polynomially many adaptive queries to a fixed-prime modular language can be compiled to one such language. For the count C(q) defining a modular query, the integer power C(q)^(p-1) gives the 0/1 answer modulo p. Its complement is 1-C(q)^(p-1) modulo p. Sums, products, and constant shifts of these residues are realized by nondeterministic choices, sequential simulation, and constant extra accepting branches. Guess the deterministic reduction's oracle-answer transcript, simulate its queries, multiply the corresponding true/false-answer indicators, and count only transcripts ending in acceptance. Use uniquely padded transcripts; only the correct transcript contributes 1 modulo p. The construction is polynomial for fixed p and polynomially many queries and relativizes to A. This supplies P^{Mod_p P^A,A}=Mod_p P^A and the desired upper bound for adaptive algebraic access.

Therefore for every A and fixed prime p,

    P^{Atilde^[p]} subseteq Mod_p P^A.

In particular, extension degree and cardinality may grow as allowed by polynomial-size representations; this does not defeat the separating language. This statement also covers p=2. Do NOT infer equality with Mod_2 from access to F_2 alone.

### 5.2 Odd-characteristic lower bound in the concrete GI1 space

For any fixed standard counting machine M, express its accepting paths by fixed-length binary choice strings z of polynomial length ell(n) and a deterministic polynomial-time predicate R^A(u,z). A choice occurrence has one canonical encoding; unused or invalid branch codes and nonzero padding after halt reject. Thus sum_z R^A(u,z) equals the exact accepting count, with no new multiplicity.

Compile the deterministic predicate (F) and fix the corresponding table index i. For fixed u and all z of length ell, prepare the GI1 row x(u,z) encoding its fixed table and the correctly scaled polynomial clock. Use a fixed-length input pairing with u and a contiguous z block; all the other bits of the row (including length/clock fields) are independent of z. Row lengths r are polynomial in n, and malformed branch words simply have a false predicate. For A in X*, GI1 gives

    sum_{|y|=r} A(x(u,z)||y) = R^A(u,z).

For an odd prime p, put 1/2 in the ell variable z coordinates and in all r suffix coordinates, with all other row bits fixed to the corresponding Boolean constants. The multilinear sum formula gives

    2^(ell+r) Atilde_{F_p}(point) = #M^A(u) (mod p).

This is a polynomial-size query for each fixed M. It uses the fixed-machine compilation only, never uniform membership of K* in NP. Hence for any A in X* and each odd prime p,

    P^{Atilde_{F_p}} = Mod_p P^A.

The forward inclusion is §5.1 and the reverse decides the nonzero residue of the displayed value.

For the multi-characteristic model, the same identity gives the residues of each #P^A count modulo polynomially many distinct odd primes. There are polynomially many choice bits ell, so the count is at most 2^ell. Choose ell+1 distinct odd primes of polynomial magnitude (standard elementary prime-count bounds suffice), enumerate them by deterministic sieve/trial division, and use the Chinese remainder theorem with product strictly greater than 2^ell. This reconstructs the count in polynomial time. Conversely, with a #P^A oracle, each weighted coordinate sum of a multilinear query can be evaluated by a polynomial-time counting machine; even a variable p is handled using binary guesses of an integer less than the weight, not p separate physical instructions. Reduce the returned exact count modulo p. Uniform efficient field representations are required as stated above.

Thus in the stated multi-characteristic model and for A in X*,

    P^{Atilde[poly]} = P^{#P^A} = P^{PP^A}.

The latter equality uses binary search for polynomial-bit counts via threshold queries, and the usual counting definition of PP. The relativized Toda theorem then gives PH^A ⊆ P^{Atilde[poly]}. Alternatively for the particular target, count nonempty rows via their unique NP/UP verifiers, and compare that count with 2^m. No Toda theorem is needed merely to place L_A in the multi-characteristic class.

For separating A this proves the characteristic-vs-field-size separation claimed in the revised §7. It is analytic; no new Lean field or CRT library is asserted. It is not an unrestricted algebrization barrier bypass and not a lower bound against all multi-prime regimes.

### 5.3 Randomized fixed-characteristic upper bound: required correction

Let L in Sigma_2^{P,A}, A in X*. Write L(u) iff some z of length ell satisfies a coNP^A predicate V(u,z). By NP^A=UP^A there is a polynomial-time unambiguous verifier for its complement with count c(u,z)=1-V(u,z).

Use **affine** maps h(z)=Mz+b over F_2, with independent uniformly random binary matrix M and offset b. Strictly linear maps with target zero are not a pairwise-independent uniform family (zero always maps to zero). The number K of z with h(z)=0 is

    K = 0, if the system Mz=b is inconsistent,
        2^(ell-rank M), otherwise.

The old v5 formula omitted the inconsistent case. Gaussian elimination computes K modulo 3. The number D=sum_{h(z)=0} c(u,z) is a #P^A count: guess z, test the affine condition, then run the unambiguous complement verifier. Therefore

    C_h = K-D = number of true witnesses in the affine fiber.

A single shifted Mod_3 test of D+(-K mod 3) decides whether C_h is nonzero modulo 3, and is realizable in deterministic F_3 algebraic access by §5.2. It is important to test the difference, not to assume a single unshifted Boolean Mod_3 query returns a ternary residue.

If there are no true witnesses, all tests reject. If there are s>=1 witnesses, choose k=ceil(log2 s)+1, so 2s<=2^k<4s, with 1<=k<=ell+1. For a uniformly random affine map to k bits, each individual witness maps to zero with probability 2^-k, and distinct witnesses have independent outputs. The union bound conditional on one chosen witness gives

    Pr[exactly one true witness in the fiber]
    >= s/2^k - s(s-1)/2^(2k) >= 1/8.

The algorithm tries every k from 1 through ell+1, eight independent maps per k. One k has this success guarantee, so the probability of acceptance exceeds 1/2 on yes inputs. The algorithm has polynomial time, and no false positives. This works also for ell=0.

Consequently Sigma_2^{P,A} ⊆ RP^{Atilde_{F_3}} for A in X*, and the separation is specifically deterministic. The affine correction and the shifted test close the stated proof gap without modifying G9c or the main result.

## 6. Manuscript changes before submission

The local v5 draft is not the current certified theorem statement. Apply these changes to a new revision, preserving old sources:

1. Abstract, introduction, conclusion: distinguish the unconditional concrete existence theorem from the verified conditional composition and its analytic conventional-model realizations. Cite 1,093 axiom reports in one cumulative zero-import source (not 1,093 unrelated new mathematical discoveries). Report 28 suites and six independent controls; clearly attribute the Linux run.
2. Preliminaries: specify X* and `g9bUniverse` explicitly. Replace uniform NP-completeness of K* with the fixed-index counted simulation and direct suffix proof. Preserve the old row code syntax and full suffix range, not only positive markers. State the strict prefix boundary |q|<2*cut.
3. Recursive switching proof: replace the old lower-family count by the exact conservative `g4LowerBudget` at source line 8438:

       H_lower = H [ B + (2B+1)^((w+1)s) (M+1) ],
       M=(2B+1)^w.

   Explain tagged memory, full/restricted families, and repeated kernel occurrences; do not treat the old smaller expression as the verified one. The law is fixed before the requested family; a successful outcome may depend on the family. The all-bits application requests the one-literal family for all real IDs before selecting an outcome. The surviving-coordinate marginal is the same original weighted law, not the success-conditioned law.
4. Numerical closure: report the checked dyadic integer conditions and `g8_numeric_ready` as the end-to-end readiness proof. The G8 schedule deliberately uses a much larger number of stages than O(log m). The sharper O(log m) minimal-height construction and the quasipolynomial depth/exponential survival asymptotic bounds are a separate analytic statement from Cycle 13, using the corrected family budget. Do not infer that asymptotic statement from the G8 schedule.
5. Main theorem proof: cite `g7Limit`/`g9b_concrete_prefix` and the prefix transport; explain exact accepting-path multiplicity. State density in X* only and distinguish density from measure/probability.
6. Algebraic access: replace §7 with the explicit arguments in §5 above or move the consequences to a separate analytic section. In particular clarify the allowed variable field descriptions and repair the affine-hash formula. The algebraic consequences are not part of the current 1,093-report Lean certificate.
7. Appendix: use the current cumulative source, archive SHA-256, exact toolchain, two permitted axiom dependencies, and a theorem crosswalk. The historical 45-theorem appendix may be kept as a historical note only, not as the current evidence.

These are manuscript-to-certificate corrections. They do not identify a counterexample to the verified main theorem. The old draft has not been edited in this cycle.

## 7. Claim-to-witness crosswalk

All locations refer to the exact verified source SHA-256 in `AUDIT_EVIDENCE.json`.

| Claim | Witness | Scope |
|---|---|---|
| Finite recursive switching on actual dense law | `g4d_dense_tower_switching` | Kernel, finite assumptions explicit |
| Joint supported state and depth/degree margin | `g4e_dense_joint_witness` | Kernel, same law |
| Modular mismatch on that cube | `g6_dense_finite_mod_error` | Kernel, explicit finite Fermat interface |
| Actual strings, GI1 and completed prefix | `g6c_completed_dense_error` | Kernel, numeric hypotheses |
| Error from any compatible prefix | `g6d_prefix_error` | Kernel, numerical certificate |
| One oracle, arbitrarily late errors | `g7_simultaneous_exists` | Kernel under readiness and admission |
| Universal numeric certificates | `g8_numeric_ready` | Kernel, no additional premise |
| Admission iff ordinary prime | `g9_prime_check_iff` | Kernel |
| Concrete indexed/table separation | `g9b_language_separation` | Kernel, unconditional in that universe |
| Same-space prefix extension | `g9b_concrete_prefix` | Kernel |
| Exact table witness and counted transfer | `g9c_numbered_table`, `g9c_table_witness` | Kernel |
| Literal quantified target | `g9c_relation_table`, `g9c_target_exists_forall` | Kernel, standard implementation analytic |
| Standard-shaped composition | `g9c_language_transfer`, `g9c_prefix_transfer` | Kernel under F,V; F,V analytic |
| Conventional-class theorem, topological genericity | §§3–4 of this audit and G9c analytic audit | Analytic interpretation |
| Fixed/multi-characteristic and randomized conclusions | §5 of this audit | Analytic, not kernel-certified |

## 8. Literature and independent review

Glaßer–Wechsung (2003), Theorem 5, already constructs a unique-witness coding with UP=NP and a function-class separation min-P not contained in #P; Corollary 4 and Theorem 8 already give UP=NP≠coNP. The earlier result is not the same as one unary Sigma_2 language outside every fixed-prime modular counting language class. Do not advertise the earlier first-level separation or the even/odd unique-marker coding itself as novel. Grochow (2023), Open Question 1.2, asks for UP=NP with an infinite PH. The present result does not solve that question. The checked bibliography supports positioning the proposed contribution as the recursive restriction mechanism and the simultaneous fixed-prime separation under unique-witness coding. A scoped search is not an exhaustive priority search and cannot certify novelty.

References consulted (public sources):
- Glaßer and Wechsung, *Relativizing Function Classes*, J.UCS 9 (2003), 34–50, DOI [10.3217/jucs-009-01-0034](https://doi.org/10.3217/jucs-009-01-0034), especially Theorem 5, Corollary 4, Theorem 8; [article and PDF](https://www.jucs.org/jucs_9_1/relativizing_function_classes.html). Retrieved text was available; the web page-image requests failed, so no claim of fresh visual inspection of the PDF pages.
- Grochow, *Polynomial-Time Axioms of Choice and Polynomial-Time Cardinality*, Theory Comput. Syst. 67 (2023), 627–669, DOI [10.1007/s00224-023-10118-y](https://doi.org/10.1007/s00224-023-10118-y), Open Question 1.2.
- Beigel and Gill, *Counting classes: thresholds, parity, mods, and fewness*, TCS 103 (1992), 3–23, DOI [10.1016/0304-3975(92)90084-S](https://doi.org/10.1016/0304-3975(92)90084-S). The fixed-prime adaptive closure needed here is also justified directly in §5.1.
- Aaronson and Wigderson, *Algebrization: A New Barrier in Complexity Theory* (2009); [ECCC record](https://eccc.weizmann.ac.il/eccc-reports/2008/TR08-005/Paper.pdf). The explicit field-access definition in §5 avoids equating this result with all of their framework.
- Chen, Hu and Ren, *New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String*, [arXiv:2511.14038](https://arxiv.org/abs/2511.14038). Related motivation, not a certification of the present novelty.

**Remaining review request:** ask specialists to check (i) the mathematical statement/provenance of the recursive switching mechanism and its novelty, (ii) correspondence of the concrete numbered model to conventional machines, particularly the clocked path bijection, (iii) the corrected algebraic-access proof if retained. All three are suitable human review questions. No scientific acceptance or publication is implied by this audit.

**Release decision:** stop adding kernel declarations solely to increase coverage metrics. Keep G9c frozen. Prepare a corrected manuscript using this audit, and submit for independent critical review rather than describe a finished peer-reviewed or fully standard-model Lean theorem.
