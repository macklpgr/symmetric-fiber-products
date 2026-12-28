# Faces of centrally symmetric fiber products and projections

Gil Kalai conjectured in 1989 that a centrally symmetric polytope of dimension d has at least 3^d nonempty faces, counting the polytope itself. It is known up to dimension five and open from dimension six. This paper asks whether a counterexample could be put together from smaller polytopes.

Take two centrally symmetric polytopes K and D that project onto the same polytope B. Their fiber product consists of the pairs (x, y) with the same image in B. Write κ(K) for the smallest value of 3^(dim B − dim X) · N(K_X), where N counts nonempty faces and K_X is the part of K over a centrally symmetric X inside B.

> **Theorem.** The fiber product has at least **κ(K) κ(D) / 3^(dim B)** nonempty faces if
> - B is an interval, or
> - B is a cross-polytope and the vertices of D go to its vertices or its center, or
> - B is a parallelogram and D is a cross-polytope.

For a hexagon the same bound is false, and the paper gives an example.

It follows that in a counterexample of least dimension the antipodal pairs of vertices form a 3-connected matroid, and so do the pairs of facets. The paper also proves Kalai's conjecture for every centrally symmetric polytope that projects onto a cross-polytope of one dimension less, and for those that project onto a Hanner polytope with polygons over its vertices.

- The paper: [PDF](paper/main.pdf), [source](paper/main.tex), [Hexagon 2612.10287](https://hexagonmath.org/2612.10287), [interactive page](https://onlytheorems.com/paper/symmetric-fiber-products)
- The Lean proof of the interval case: [Audit.lean](lean/Audit.lean) has the statement `Audit.interval` in terms of Mathlib's own definitions
- Tests: [fiber.py](check/fiber.py), [projection.py](check/projection.py), [hexagon.py](check/hexagon.py)

## Check it yourself

You need [Lean](https://lean-lang.org/install/).

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command prints the axioms behind each theorem. They should be `propext`, `Classical.choice` and `Quot.sound`, the standard three. Our build of this folder on 28 December 2026 passed, with the output in [lean/audit.txt](lean/audit.txt). Lean covers only the interval case. The rest has ordinary proofs.

The tests need only Python 3 and use exact arithmetic. The proofs don't depend on them.

```sh
cd check
python3 fiber.py         # the bounds on several thousand random pairs, about two minutes
python3 projection.py    # the two theorems on projections, a few seconds
python3 hexagon.py       # the example over a hexagon, a few seconds
```

All three ran on this version, with the output in the `.txt` files next to them.

## Who did what

The mathematics was found and written by AI systems run by Mack Grenfell. GPT-6.3 Astra, working in Codex, found the theorems, the proofs and the example over the hexagon, and wrote the Lean proof. Claude Opus 5.6 checked the proofs again, merged several drafts, rewrote the text, and wrote the self-contained Lean statement and the tests.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
