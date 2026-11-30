import FormalConjectures.WrittenOnTheWallII.Test

/-! Reindex the star's adjacency matrix to `Fin 6`, expand the characteristic
polynomial to `X ^ 4 * (X ^ 2 - 5)`, and count its roots. -/

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.Star5_cvetkovic := by
  have e : (reindex finSumFinEquiv finSumFinEquiv (Star5.adjMatrix ℝ)).charmatrix =
      !![X, -1, -1, -1, -1, -1; -1, X, 0, 0, 0, 0; -1, 0, X, 0, 0, 0; -1, 0, 0, X, 0, 0;
        -1, 0, 0, 0, X, 0; -1, 0, 0, 0, 0, (X : ℝ[X])] := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp [adjMatrix_apply, finSumFinEquiv, Fin.addCases]
  have h : (Star5.adjMatrix ℝ).charpoly = (({√5, -√5, 0, 0, 0, 0} : Multiset ℝ).map (X - C ·)).prod := by
    rw [← charpoly_reindex finSumFinEquiv, Matrix.charpoly, e]
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring_nf
    rw [← C_pow, Real.sq_sqrt (by norm_num)]
    rfl
  unfold cvetkovic
  rw [h, roots_multiset_prod_X_sub_C]
  simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, eq_comm (a := (0 : ℝ))]
