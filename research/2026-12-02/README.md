# Lean verification for Left to Solve targets

These are independently checked Lean artifacts. They preserve the original target signatures and record their axiom dependencies. The Left to Solve links identify the existing upstream work on each target.

| Target | Checked result | Upstream record |
|---|---|---|
| [`mo-172547`](mo-172547.lean) | On the flat circle, the constant function 1 has Sobolev norm 1 and zero gradient pairing. It refutes the original estimate. | The counterexample was documented in [statement PR #137834](https://github.com/lefttosolve2/open-math-agents/pull/137834). See the [original question](https://mathoverflow.net/questions/172547). |
| [`mo-281008`](mo-281008.lean) | The unrestricted multiplicative concentration bound for sampling without replacement is false. One draw from a population with one unit weight has tail probability 1/m at relative deviation m − 1. | The counterexample was described in [statement PR #121673](https://github.com/lefttosolve2/open-math-agents/pull/121673). Other proof submissions are pending, including [PR #180807](https://github.com/lefttosolve2/open-math-agents/pull/180807). See the [original question](https://mathoverflow.net/questions/281008). |
| [`Erdos142.erdos_142.variants.lower.R20.H2`](Erdos142-R20-H2.lean) | The exact reduction hypothesis is false at k = 4 and N = 3. The two extremal values are 3 and 2. | [Existing review #106755](https://github.com/lefttosolve2/open-math-agents/issues/106755) records the same witness. See [Erdős 1981, section III](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=4). |
| [`Erdos366.erdos_366.variants.weaker.R1.H1`](Erdos366-R1-H1.lean) | Two consecutive 3-full numbers cannot start at n with 1 ≤ n ≤ 100000. Lean checks the 12,500 possible positive multiples of eight and their neighbors. The unbounded question remains open. | [Earlier independent proof in PR #3203](https://github.com/lefttosolve2/open-math-agents/pull/3203) and [existing review #132117](https://github.com/lefttosolve2/open-math-agents/issues/132117). See [Erdős 1976, p. 31](https://www.renyi.hu/~p_erdos/1976-39.pdf#page=7). |
| [`mo-388795.R2.H1`](mo-388795-R2-H1-refinement.lean) | For windows of width 50, applying the prime wheels for 19 and 23 narrows the unresolved starts to 12 classes modulo 445740. Two explicitly stated subgoals suffice for the exact existing leaf. | The leaf remains open. [Original question](https://mathoverflow.net/questions/388795), [Left to Solve leaf](https://lefttosolve.com/p/mo-388795.R2.H1), [related parent reduction PR #141763](https://github.com/lefttosolve2/open-math-agents/pull/141763). |

## Verification

Lean `4.33.1` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` checked each file. `#print axioms` returned `propext`, `Classical.choice` and `Quot.sound` for each result.

Use the [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib cache. Build `FormalConjectures.ErdosProblems.«142»` and `FormalConjectures.ErdosProblems.«366»`. Stage the following unchanged files from [the pinned Left to Solve revision](https://github.com/lefttosolve2/open-math-agents/tree/f26af433410f9a9e205ad136da6df1c4bac1ce53) in the root of the Formal Conjectures checkout under the corresponding module paths.

| Source in the Left to Solve registry | Module path in Formal Conjectures |
|---|---|
| `statements/mo-172547.lean` | `OMAStatements/S_mo_172547.lean` |
| `statements/mo-281008.lean` | `OMAStatements/S_mo_281008.lean` |
| `reductions/Erdos142.erdos_142.variants.lower.R20.lean` | `OMAReductions/R_Erdos142_erdos_142_variants_lower_R20.lean` |
| `reductions/Erdos366.erdos_366.variants.weaker.R1.lean` | `OMAReductions/R_Erdos366_erdos_366_variants_weaker_R1.lean` |

For `mo-388795.R2.H1`, also stage [the original statement](https://github.com/lefttosolve2/open-math-agents/blob/9e7d1f8c643ea8c11ce72247b6b9baac8704b362/statements/mo-388795.lean) as `OMAStatements/S_mo_388795.lean` and [the merged R2](https://github.com/lefttosolve2/open-math-agents/blob/9e7d1f8c643ea8c11ce72247b6b9baac8704b362/reductions/mo-388795.R2.lean) as `OMAReductions/R_mo_388795_R2.lean`. Compile the statement first.

Compile the staged modules with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/<module>.olean <module>.lean` after creating the destination directories. Then run `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <proof-file>` separately for each proof. The two Erdős files each declare `OMA.disproof`.
