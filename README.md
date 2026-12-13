# Two generators for the Hausdorff spectrum of weakly regular branch groups

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-13 · [Version 1, 2026-12-13](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/6290c281d6646666b33cf09694ec848756c6c222)

[Paper page](https://ghoulrabbit.github.io/two-generators-weakly-branch/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Is the finitely generated Hausdorff spectrum of a weakly regular branch profinite group the whole interval?

Yes. For every α in [0,1], two tree automorphisms generate a closed subgroup H of strong level dimension α. The same holds for its closed derived subgroup. One generator always gives zero. This answers Question 4 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri with the optimal generator bound. The group need only be closed and level-transitive on a regular d-ary rooted tree and contain a nontrivial subgroup containing its own rigid copies. In every quotient Q of the depth-m group, each of the two logarithmic image sizes differs from α log |Q| by at most C d^((1−ε)m). The constants precede the choice of α. In the finitely generated regular branch case the resulting pair works for every normal filtration.

[Question 4, Corollary C](https://arxiv.org/pdf/2504.11948v1#page=4) · [Iterated wreath products](https://arxiv.org/pdf/2504.11948v1#page=5) · [Unrestricted spectrum](https://arxiv.org/abs/2505.23142) · [Regular branch comparison](https://ghoulrabbit.github.io/branch-groups-filtrations/)

## 弱正则分支预有限群的有限生成豪斯多夫谱是整个区间吗？

答案是肯定的。任给零到一之间的维数，两个生成元就够了，而且一个生成元总是得到零。无需假定整个群有限生成，也无需一个正规的分支子群。对每个目标维数，同一组元素生成的闭子群和它的闭交换子群在层滤过下都达到该强维数。对拓扑有限生成的正则分支群，结论同时适用于所有正规滤过。 Lean 已形式化任意层有限商的统一误差界、两组极限、单生成元上界及正则分支情形的全部正规滤过。豪斯多夫维数的指标公式另引 Barnea 与 Shalev 的定理。

## Formal verification

The formalization proves the uniform bounds for all finite images of levels, convergence of the logarithmic ratios for both groups, the one-generator obstruction and the regular branch corollary for all normal filtrations. It includes the construction of the two automorphisms, the estimates and the passage to an open normal branching subgroup in the regular case. The separate metric interpretation uses Barnea and Shalev. Section 7 gives the integer parameters used in the formal proof.

Lean 4.19.0 rebuilt all 54 modules in an empty object directory. The verification record reports the axiom dependencies of 666 declarations. [Main file](lean/WeakDimension.lean) · [Scope and reproduction](lean/README.md)

The independent finite checks use Python 3 and the standard library. Run `python verify.py` at the root to test commutator recovery on unequal cycles and all 91 normal subgroups of D₈ × D₈. [Finite checks](verify.py) · [Results](verification.txt).

Zirun Nie set the research goal and requested explicit proofs and reproducible checks. Astra, the OpenAI Codex assistant, selected the problem, developed the proofs, wrote the manuscript and programs and checked the formalization. This is a preprint.

PDF SHA-256 `05271f91dc4a47cda306bdff687c3d9e6c724cd520203d64d7af56ac41513e81`.

## Citation

Zirun Nie. Two generators for the Hausdorff spectrum of weakly regular branch groups. Preprint, version 2, 2026-12-13. https://ghoulrabbit.github.io/two-generators-weakly-branch/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/6290c281d6646666b33cf09694ec848756c6c222).
