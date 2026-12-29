# Two generators for the Hausdorff spectrum of weakly regular branch groups

Zirun Nie · Qiuzhen College, Tsinghua University · Version 4.0 · 2026-12-16 · [Version 3.0, 2026-12-16](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/8fbb2c30ba5734a63fe1831354fff93dac42379d) · [Version 2, 2026-12-13](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/b27412ae8a41937da0e43a843b07df256d3ad6ee) · [Version 1, 2026-12-13](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/6290c281d6646666b33cf09694ec848756c6c222)

[Paper page](https://ghoulrabbit.github.io/two-generators-weakly-branch/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification-4.37.1.json)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/c822e80bde9069d82335837124c11a2e2b097a10). The manuscript remains at version 4.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Finitely generated spectra of weakly regular branch groups

Is the finitely generated Hausdorff spectrum of a weakly regular branch profinite group the whole interval?

Yes. For every α in [0,1], two tree automorphisms generate a closed subgroup H of strong level dimension α. The same holds for its closed derived subgroup. One generator always gives zero. This answers Question 4 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri with the optimal generator bound. The group need only be closed and level-transitive on a regular d-ary rooted tree and contain a nontrivial subgroup containing its own rigid copies. In every quotient Q of the depth-m group, each of the two logarithmic image sizes differs from α log |Q| by at most C d^((1−ε)m). The constants precede the choice of α. In the finitely generated regular branch case the resulting pair works for every normal filtration.

[Question 4, Corollary C](https://arxiv.org/pdf/2504.11948v1#page=4) · [Iterated wreath products](https://arxiv.org/pdf/2504.11948v1#page=5) · [Unrestricted spectrum](https://arxiv.org/abs/2505.23142) · [Regular branch comparison](https://ghoulrabbit.github.io/branch-groups-filtrations/)
## Normal spectra of two-generated subgroups

Can one fixed two-generated subgroup have full normal Hausdorff spectrum?

Yes. We construct a closed two-generated subgroup Γ of full strong level dimension. For each α in [0,1] one can choose g and c in Γ so that the closed subgroup they generate, its closed derived group and the normal closure of [g,c] in Γ all have strong level dimension α. The same g works for every α. The second generators can be chosen in one abelian subgroup of the closed derived group of Γ.

For open subgroups of topologically finitely generated regular branch profinite groups, Theorem 10.1 gives separate dimensions in the different eventual orbits. Constant profiles work simultaneously for all normal filtrations induced by the larger group.

[Open subgroups, p. 18](paper.pdf#page=18) · [Normal spectrum, p. 22](paper.pdf#page=22) · [One normal generator, p. 27](paper.pdf#page=27)

## Prescribed dimension profiles

How much can one prescribe beyond Hausdorff dimension?

In a chain of index-p steps write 1 when the order of the image of a subgroup is multiplied by p and 0 when it stays fixed. In the free pro-p group on two generators, one fixed normal chain works for every target string. The difference in the number of ones in the first n places is O(n^(1−η)) for a fixed positive η. A pair with fixed first generator, its derived subgroup and the normal closure of its commutator satisfy this estimate simultaneously. The estimate controls prefix counts. It allows strings to disagree at individual positions.

On a separate chain within Γ, Theorem 11.1 tracks every nondecreasing 1-Lipschitz function starting at zero, on a logarithmic scale. Theorems 12.1 and 13.1 characterize joint cluster sets for continuous families, both at all times and along a prescribed subsequence. At powers of two on an index-p chain, an observed limit of 1/2 is consistent with all intermediate limits from 1/3 to 2/3. These endpoints are sharp.

[Growth, p. 29](paper.pdf#page=29) · [Joint limits, p. 34](paper.pdf#page=34) · [Sampling, p. 39](paper.pdf#page=39) · [Scalar criterion, p. 41](paper.pdf#page=41) · [Free pro-p groups, p. 43](paper.pdf#page=43)

## 弱正则分支拟有限群的有限生成豪斯多夫谱

弱正则分支预有限群的有限生成豪斯多夫谱是整个区间吗？

答案是肯定的。任给零到一之间的维数，两个生成元就够了，而且一个生成元总是得到零。无需假定整个群有限生成，也无需一个正规的分支子群。对每个目标维数，同一组元素生成的闭子群和它的闭交换子群在层滤过下都达到该强维数。对拓扑有限生成的正则分支群，结论同时适用于所有正规滤过。 Lean 已形式化任意层有限商的统一误差界、两组极限、单生成元上界及正则分支情形的全部正规滤过。豪斯多夫维数的指标公式另引 Barnea 与 Shalev 的定理。

## 两生成元子群的正规豪斯多夫谱

能在树群中固定一个两生成元子群，使它的正规豪斯多夫谱充满整个区间吗？

可以。第 9 节固定一个满维的两生成元闭子群 Γ。任给一个维数，都能在 Γ 里找出一对元素，使它们生成的闭子群、该群的闭交换子群、两元素的交换子在 Γ 中的正规闭包，同时达到这个强维数。第一个元素可以始终固定。第 10 节把结论推广到有限生成正则分支群的开子群，并允许不同轨道有不同的目标维数。

## 倍增子序列上的维数极限

如果只在步数翻倍时观察，可能漏掉哪些极限？

在每步指数为素数 p 的正规滤过中，记录子群的像在前 n 步里增大了几次，再除以 n。假如每次步数翻倍时看到的比例趋向一半，其他时刻的比例还能反复逼近三分之一和三分之二。第 13 节给出所有采样时刻的判据。第 14 节把实现放进秩二自由 pro-p 群，滤过在选目标之前就固定。

## Formal verification

Lean proves the original two-generator assertion and verifies selected arguments in Sections 8–14. The latter checks include separation of tree addresses, finite products of commutators, quotient estimates, rounding, cluster set conditions, scalar sampling bounds and the index comparison for lifts. The infinite constructions and the sufficiency proofs in those sections are given in the paper.

The formalization proves the uniform bounds for all finite images of levels, convergence of the logarithmic ratios for both groups, the one-generator obstruction and the regular branch corollary for all normal filtrations. It includes the construction of the two automorphisms, the estimates and the passage to an open normal branching subgroup in the regular case. The separate metric interpretation uses Barnea and Shalev. Section 7 gives the integer parameters used in the formal proof.

Lean 4.37.1 checked all 66 modules. The verification record reports the axiom dependencies of 722 declarations. [Main file](lean/WeakDimension.lean) · [Scope and reproduction](lean/README.md)

The independent finite checks use Python 3 and the standard library. Run `python verify.py` at the root to test commutator recovery on unequal cycles and all 91 normal subgroups of D₈ × D₈. [Finite checks](verify.py) · [Results](verification.txt). The new checks use [orbit_examples.py](orbit_examples.py) for triangular lifts and [verify_blocks.py](verify_blocks.py) for shifts and finite digit tails. [Orbit results](orbit_examples.txt) · [Block results](block_examples.txt) · [Growth and sampling](verify_growth.py) · [Results](growth_examples.txt).

I set the research goal and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the problem, developed the proofs, including the results on normal closures, growth and sampling, wrote the manuscript and programs and checked the formalization. This is a preprint.

PDF SHA-256 `2ed95d0333c76cf93b4879153e6a32ed1f1f1a16159fe1402e8108dfbd0e6430`.

## Citation

Zirun Nie. Two generators for the Hausdorff spectrum of weakly regular branch groups. Preprint, version 4.0, 2026-12-16. https://ghoulrabbit.github.io/two-generators-weakly-branch/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/two-generators-weakly-branch/tree/6290c281d6646666b33cf09694ec848756c6c222).