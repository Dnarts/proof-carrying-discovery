# Recursive Switching and Modular Oracle Separations under NP = UP

**Aleksandr Strand · Preprint v6.1 · 30 November 2026 · English original and full Russian translation**

[**Читать русский препринт (PDF, 28 страниц)**](recursive_switching_np_up_ru.pdf) · [**Read the English preprint (PDF, 25 pages)**](recursive_switching_np_up_en.pdf)

## Main result

There exists an oracle $A$ such that $\mathrm{NP}^A=\mathrm{UP}^A$ and a single unary language $L_A$ belongs to $\Sigma_2^{P,A}$ but not to $\mathrm{Mod}_p\mathrm{P}^A$ for any prime $p$. The separating oracles form a dense $G_\delta$ in the specified concrete unique-witness space. The construction preserves compatible finite prefixes and yields arbitrarily late errors for each fixed polynomially clocked modular machine.

The work concerns relativized complexity classes. It does **not** prove unrelativized NP = UP, settle P versus NP, or establish an infinite polynomial hierarchy.

## Popular companion · Научно-популярное приложение

**When Uniqueness Is Not Enough / Когда единственности недостаточно** (30 November 2026)

Removing ambiguity from verification does not remove every computational barrier. The companion explains why this is true in the constructed oracle world, how the available operations affect what can be computed, and why a system might benefit from changing representations rather than simply reasoning for longer. Its proposals for AI architectures are research hypotheses, not consequences of the oracle theorem.

| Language | Read | Source |
|---|---|---|
| English | [PDF](explainer/ambiguity_and_limits_en.pdf) | [TeX](explainer/ambiguity_and_limits_en.tex) |
| Русский (оригинал) | [PDF](explainer/ambiguity_and_limits_ru.pdf) | [TeX](explainer/ambiguity_and_limits_ru.tex) |

The companion is distributed separately from the frozen research bundle.

## Proof and verification

| Material | Current version |
|---|---|
| [English PDF](recursive_switching_np_up_en.pdf) · [English TeX](recursive_switching_np_up_en.tex) | v6.1, 25 pages (canonical original) |
| [Русский PDF](recursive_switching_np_up_ru.pdf) · [Русский TeX](recursive_switching_np_up_ru.tex) | v6.1, 28 pages (full translation) |
| [Russian translation build report](TRANSLATION_BUILD_RU.json) | 56 displayed formula blocks and 58 labels checked; LuaLaTeX |
| [Cumulative Lean source](verification/cycle18/GlobalSingletonEncoding.lean) | G9c, Lean 4.36.0 |
| [Verification status](verification/cycle18/LEAN_STATUS.json) · [Kernel log](verification/cycle18/LEAN_VERIFICATION.log) · [Replay report](verification/VERIFICATION.md) | Recorded Linux replay: 1,093 declarations, 28 Python suites, 6 additional controls; no errors, warnings, `sorryAx`, or `Classical.choice` |
| [Semantic audit](verification/cycle18/ANALYTIC_AUDIT_18.md) | G9c |
| [Final mathematical audit](verification/FINAL_AUDIT_EN.md) · [Audit ZIP](verification/RS_cycle19_G10_release_audit.zip) | G10 |
| [Manuscript build](MANUSCRIPT_BUILD.json) · [Editorial patch](V6_TO_V6_1.patch) | v6 to v6.1 |

The Lean kernel verifies the concrete operational separation and the composition of two explicit counted-machine interfaces. Their realization for conventional multitape machines, topology, and algebraic consequences are analytic. The archived verification log is the evidence for the reported run; this editorial and repository update does not recompile Lean. Independent scientific peer review and confirmation of novelty remain pending.

## Complete release and reproduction

The frozen English submission ZIP is preserved **byte for byte** in 14 binary segments under `verification/bundle_parts/`, rather than in a single large Git blob. The readable files above are also available directly. The Russian v6.1 translation is provided separately in this directory; it is not included in the frozen English submission ZIP and does not modify its proof evidence or manifest. The ZIP includes the original G9c archive with its full ancestry, original and repaired logs, patches, independent tests, and replay tools, and the G10 audit.

From this directory in a repository checkout, reconstruct the full release with Python 3 (standard library only):

```sh
python3 restore_bundle.py
sha256sum -c BUNDLE_SHA256SUMS.txt
unzip rs_bundle.zip -d release
```

If you only want the release, [download restore_bundle.py](https://raw.githubusercontent.com/Dnarts/proof-carrying-discovery/main/papers/recursive-switching-np-up/restore_bundle.py) and run `python3 restore_bundle.py --download`. The script retrieves missing segments from this public repository and checks every segment, the complete archive, its internal manifest, and the frozen G9c archive hash. It refuses a mismatching existing ZIP. No credentials or third-party packages are required.

SHA-256 of the reconstructed ZIP:

```text
e29e252b50f0cf626c1a6bb7b721137a43d85ad534cb373c3e07501a86e1d8f7
```

To replay the kernel, unpack `release/verification/RS_Parallel_Cycle_18_G9c_LINUX_VERIFIED.zip` in its own directory, install official Lean 4.36.0, and follow the enclosed `VERIFICATION.md` and `cycle18/README.md`. From the extracted G9c package:

```sh
(cd cycle18 && python3 -B verify.py)
sh evidence/replay_controls.sh
```

Expected success marker: `G9C_SEMANTIC_TRANSPORT_KERNEL_PASS`. The directly browsable proof and log in this repository are snapshots; full replay uses the complete reconstructed archive.

[Directory checksums](SHA256SUMS.txt) · [Reconstructed ZIP checksum](BUNDLE_SHA256SUMS.txt) · [Extracted release manifest](EXTRACTED_BUNDLE_SHA256SUMS.txt).

## Version policy

v6.1 supersedes previous manuscripts. Earlier translations, popular explanations and superseded verification bundles are removed from the current directory, but remain available through Git history. The current English research and its full v6.1 Russian translation share the same frozen G9c evidence. The Russian PDF was compiled with LuaLaTeX; the bibliography, literal Lean signatures, theorem numbering and mathematical formulas are preserved, with translated prose and mathematical text labels. No historical translation or popular explanation has been restored. The Zenodo record has not been updated as part of this GitHub revision.
