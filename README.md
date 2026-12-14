# Clique sums and planar duality for inverse powers of spanning-tree polynomials

The preprint answers the clique-gluing and planar-duality questions in [Scott and Sokal, Acta Mathematica 213 (2014), §7.1, Remarks (1)–(2), pp. 376–377](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6797-11511_2014_Article_121.pdf#page=54). It proves closure under clique sums of arbitrary order and gives, for each non-half-integer beta greater than one, a plane graph in the class whose dual lies outside the class. The octahedron is an additional minor-minimal obstruction for beta in (1, 3/2), not a full excluded-minor classification.

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

Lean proves abstract finite-difference closure under joint translation and checks the finite octahedral graph and rational rank certificate. The graph elimination / Schur complement bridge and the analytic argument are paper proofs, not Lean results. The exact Python script independently checks the finite octahedral certificate, all its single-step minors, and its dual.

```sh
python3 -I verification/exact_octahedron.py
cd lean
lake update
lake exe cache get
lake build
lake env lean -j1 -DwarningAsError=true Audit.lean
```

AI assistance was used in developing, drafting, and internally reviewing the work. Internal review is not external peer review.
