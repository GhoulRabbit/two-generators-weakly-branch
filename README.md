# Two generators for the Hausdorff spectrum of weakly regular branch groups

Zirun Nie · Qiuzhen College, Tsinghua University · 13 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/two-generators-weakly-branch/) · [TeX source](paper.tex)

## Is the finitely generated Hausdorff spectrum of a weakly regular branch profinite group the whole interval?

Yes. For every α in [0,1], two tree automorphisms generate a closed subgroup H of strong level dimension α. The same holds for its closed derived subgroup. One generator always gives zero. This answers Question 4 of Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri with the optimal generator bound.

The group need only be closed and level-transitive on a regular d-ary rooted tree and contain a nontrivial subgroup containing its own rigid copies. In every quotient Q of the depth-m group, each of the two logarithmic image sizes differs from α log |Q| by at most C d^((1−ε)m). The constants precede the choice of α. In the finitely generated regular branch case the resulting pair works for every normal filtration.

## 弱正则分支预有限群的有限生成豪斯多夫谱是整个区间吗？

答案是肯定的。任给零到一之间的维数，两个生成元就够了，而且一个生成元总是得到零。无需假定整个群有限生成，也无需一个正规的分支子群。对每个目标维数，同一组元素生成的闭子群和它的闭交换子群在层滤过下都达到该强维数。对拓扑有限生成的正则分支群，结论同时适用于所有正规滤过。

## Relation to earlier work

Question 4 is on page 4 of arXiv:2504.11948v1. The earlier Corollary C assumed a finitely generated normal branching subgroup of full dimension. We store generators of finite rigid images on long cycles at a sequence of levels and isolate each tuple by iterated commutators. The separate regular branch paper proves the bounded-depth comparison used for the last corollary. The existence result here concerns selected pairs. The random-pair conjecture remains separate.

[Question 4, Corollary C](https://arxiv.org/pdf/2504.11948v1#page=4) · [Iterated wreath products](https://arxiv.org/pdf/2504.11948v1#page=5) · [Unrestricted spectrum](https://arxiv.org/abs/2505.23142) · [Regular branch comparison](https://ghoulrabbit.github.io/branch-groups-filtrations/)

## Verification and scope

Finite checks isolate 256 rows on eight cycles of unequal lengths in a binary tree, test 9,920 leaf evaluations of actual commutators, and enumerate all 91 normal subgroups of the direct square of the dihedral group of order eight. In 55 quotients the factor images overlap. The proof for all depths and arbitrary groups is in the paper.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Astra, the OpenAI Codex assistant, developed the construction and proofs, wrote the paper and ran the finite checks. This is a preprint without peer review or formal verification.

PDF SHA-256 `91da8bcbbfcba0028d44ec19d8e899a9a394729cbd93018d7963ac3647b92c3b`.

## Citation

Zirun Nie. Two generators for the Hausdorff spectrum of weakly regular branch groups. Preprint, version 1.0, 13 December 2026. https://ghoulrabbit.github.io/two-generators-weakly-branch/
