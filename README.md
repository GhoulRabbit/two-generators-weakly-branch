# Two generators for the Hausdorff spectrum of weakly regular branch groups

Zirun Nie · Qiuzhen College, Tsinghua University · Version 3.0 · 2026-12-16 · [Version 2, 2026-12-13](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/b27412ae8a41937da0e43a843b07df256d3ad6ee) · [Version 1, 2026-12-13](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/6290c281d6646666b33cf09694ec848756c6c222)

[Paper page](https://ghoulrabbit.github.io/two-generators-weakly-branch/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Is the finitely generated Hausdorff spectrum of a weakly regular branch profinite group the whole interval?

Yes. For every α in [0,1], two tree automorphisms generate a closed subgroup H of strong level dimension α. The same holds for its closed derived subgroup. One generator always gives zero. This answers Question 4 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri with the optimal generator bound. The group need only be closed and level-transitive on a regular d-ary rooted tree and contain a nontrivial subgroup containing its own rigid copies. In every quotient Q of the depth-m group, each of the two logarithmic image sizes differs from α log |Q| by at most C d^((1−ε)m). The constants precede the choice of α. In the finitely generated regular branch case the resulting pair works for every normal filtration.

[Question 4, Corollary C](https://arxiv.org/pdf/2504.11948v1#page=4) · [Iterated wreath products](https://arxiv.org/pdf/2504.11948v1#page=5) · [Unrestricted spectrum](https://arxiv.org/abs/2505.23142) · [Regular branch comparison](https://ghoulrabbit.github.io/branch-groups-filtrations/)

## Can one fixed two-generated subgroup have full normal Hausdorff spectrum?

Yes, for the induced level filtration. Inside every ambient group of Theorem 1.1 there is a fixed closed two-generated subgroup Γ of full strong dimension. Theorem 9.1 constructs a product of nontrivial closed normal subgroups of Γ, inside the closed derived subgroup. Selecting factors of weights d⁻ˡ realizes every value in [0,1]. A single first generator also suffices for all target dimensions in the original problem, with all second generators commuting.

For open subgroups of finitely generated regular branch profinite groups, Corollary 9.3 realizes the full cube of normal dimensions for fixed induced filtrations, one per eventual orbit. Constant profiles work simultaneously for all induced normal filtrations, including in profinite groups topologically commensurable with the original group.

[Open subgroups, p. 15](paper.pdf#page=15) · [Normal spectrum, p. 19](paper.pdf#page=19)

## 弱正则分支预有限群的有限生成豪斯多夫谱是整个区间吗？

答案是肯定的。任给零到一之间的维数，两个生成元就够了，而且一个生成元总是得到零。无需假定整个群有限生成，也无需一个正规的分支子群。对每个目标维数，同一组元素生成的闭子群和它的闭交换子群在层滤过下都达到该强维数。对拓扑有限生成的正则分支群，结论同时适用于所有正规滤过。 Lean 已形式化任意层有限商的统一误差界、两组极限、单生成元上界及正则分支情形的全部正规滤过。豪斯多夫维数的指标公式另引 Barnea 与 Shalev 的定理。

## 能在树群中固定一个两生成元子群，使它的正规豪斯多夫谱充满整个区间吗？

可以。第 9 节先固定一个满维的两生成元闭子群 Γ，再在 Γ 的闭交换子群内构造一族彼此独立、在 Γ 中正规的闭子群。二叉树上的权重是 1/2、1/4、1/8 等，按二进制展开选取相应因子即可得到任意指定的强维数。这里用的是由环境树群诱导的滤过。第 8、9 节还给出了开子群上按轨道分别指定维数的结果。新版 Lean 核对有序乘积、不同子树的相位分离和支撑的群论步骤，完整构造与极限论证见正文。

## Formal verification

Section 8 treats arbitrary finite quotients of open subgroups. OrbitRecovery proves the finite ordered-product inequality. Section 9 constructs normal subgroups inside a fixed two-generated group. PhaseSeparation verifies the exclusion of other blocks by the phase shifts. ExactSupport verifies the normal-kernel argument under the stated projection and commutation hypotheses. The full statements of Sections 8 and 9 rely on the proofs in the text.

The formalization proves the uniform bounds for all finite images of levels, convergence of the logarithmic ratios for both groups, the one-generator obstruction and the regular branch corollary for all normal filtrations. It includes the construction of the two automorphisms, the estimates and the passage to an open normal branching subgroup in the regular case. The separate metric interpretation uses Barnea and Shalev. Section 7 gives the integer parameters used in the formal proof.

Lean 4.19.0 rebuilt all 57 modules in an empty object directory. The verification record reports the axiom dependencies of 682 declarations. [Main file](lean/WeakDimension.lean) · [Scope and reproduction](lean/README.md)

The independent finite checks use Python 3 and the standard library. Run `python verify.py` at the root to test commutator recovery on unequal cycles and all 91 normal subgroups of D₈ × D₈. [Finite checks](verify.py) · [Results](verification.txt). The new checks use [orbit_examples.py](orbit_examples.py) for triangular lifts and [verify_blocks.py](verify_blocks.py) for shifts and finite digit tails. [Orbit results](orbit_examples.txt) · [Block results](block_examples.txt).

Zirun Nie set the research goal and requested explicit proofs and reproducible checks. Astra, the OpenAI Codex assistant, selected the problem, developed the proofs and both extensions, wrote the manuscript and programs and checked the formalization. This is a preprint.

PDF SHA-256 `a960b35ce8bdbcb56149c062b3293673c22ba27780382b81bd17557a814b0c68`.

## Citation

Zirun Nie. Two generators for the Hausdorff spectrum of weakly regular branch groups. Preprint, version 3.0, 2026-12-16. https://ghoulrabbit.github.io/two-generators-weakly-branch/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/6290c281d6646666b33cf09694ec848756c6c222).
