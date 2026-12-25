module

public import ChaosF.Section9.Proofs.LngCSlowTest
public import ChaosF.Section9.Proofs.LngBInhEncPoint

/-! The projected tests on one time slab. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 Classical

variable {N : ℕ}

noncomputable def lngC_slow_X (D : Block N) (j : cp_Lat → Fin N) (d : cp_Lat → Pos)
    (u : ℝ) (e : cp_Lat) (i : Fin N) : ℝ :=
  inner ℝ (d e) ((D.γ u i).1 - (D.γ u (j e)).1)

noncomputable def lngC_slow_q (D : Block N) (j : cp_Lat → Fin N) (d : cp_Lat → Pos)
    (L a U σ u : ℝ) (e : cp_Lat) (i : Fin N) : ℝ :=
  lngC_slow_Q L D.ε (U/1000) ((U/1000) • mx_pt e)
    (Sparse.mark a σ u (D.γ u i)) (lngC_slow_X D j d u e i)

noncomputable def lngC_slow_f (D : Block N) (j : cp_Lat → Fin N) (d : cp_Lat → Pos)
    (L a U σ u : ℝ) (e : cp_Lat) (i : Fin N) (v : Pos) : ℝ :=
  lngC_slow_force L D.ε a (U/1000) ((U/1000) • mx_pt e)
    (Sparse.mark a σ u (D.γ u i)) (u-σ) (lngC_slow_X D j d u e i) v

noncomputable def lngC_slow_k (D : Block N) (H : Entries N) (n : ℕ) (u : ℝ) (i : Fin N) : ℝ :=
  Sparse.level (par D) (before D H n) (entry D H) D.γ u (Sparse.mark (par D).H 0 u (D.γ u i))

noncomputable def lngC_slow_v (D : Block N) (u : ℝ) (i l : Fin N) : Pos :=
  charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)

end ChaosF.Proofs
