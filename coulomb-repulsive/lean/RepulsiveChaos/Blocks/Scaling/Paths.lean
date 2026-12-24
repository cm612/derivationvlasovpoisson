module
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Blocks.Entries.Basic

@[expose] public section
namespace RepulsiveChaos

open Set

lemma rs_core_pos' (δ : ℝ) (N : ℕ) (hN : 0 < N) : 0 < coreRadius δ N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  unfold coreRadius
  exact Real.rpow_pos_of_pos hN0 _

lemma rs_bump_pos' (δ : ℝ) (N : ℕ) (hN : 0 < N) : 0 < bumpW δ N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  unfold bumpW
  exact Real.rpow_pos_of_pos hN0 _

/-- (RS3) The rescaled paths are `C¹` with the right derivatives: for `x u i := core⁻¹ • (blockPath b (core u/W) i).1`, `v u i := W⁻¹ • (blockPath b (core u/W) i).2` we have `HasDerivAt x (v u i) u`
(chain rule with `blockPath_regular`: position derivative is the velocity; factor `core/W · core⁻¹ = W⁻¹`) and `HasDerivAt v ((core/W²) • force) u`. -/
theorem rescaled_paths_deriv {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (u : ℝ) (i : Fin N) :
    HasDerivAt (fun u' => (coreRadius b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u'/bumpW b.δ N) i).1)
        ((bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).2) u ∧
    HasDerivAt (fun u' => (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u'/bumpW b.δ N) i).2)
        ((coreRadius b.δ N/(bumpW b.δ N)^2) • force b.δ b.σ (blockPath b (coreRadius b.δ N*u/bumpW b.δ N)) i) u := by
  obtain ⟨_, _, hD⟩ := blockPath_regular b hg
  have hNpos : 0 < N := i.pos
  have hc : 0 < coreRadius b.δ N := rs_core_pos' b.δ N hNpos
  have hW : 0 < bumpW b.δ N := rs_bump_pos' b.δ N hNpos
  have hcomp : ∀ t, HasDerivAt (fun t => blockPath b t i) (field b.δ b.σ (blockPath b t) i) t :=
    fun t => hasDerivAt_pi.mp (hD t) i
  have hlin : HasDerivAt (fun u' : ℝ => coreRadius b.δ N*u'/bumpW b.δ N)
      (coreRadius b.δ N/bumpW b.δ N) u := by
    convert ((hasDerivAt_id' u).const_mul (coreRadius b.δ N)).div_const (bumpW b.δ N) using 1
    ring
  have hfst : ∀ t, HasDerivAt (fun t => (blockPath b t i).1) (field b.δ b.σ (blockPath b t) i).1 t :=
    fun t => (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hcomp t)
  have hsnd : ∀ t, HasDerivAt (fun t => (blockPath b t i).2) (field b.δ b.σ (blockPath b t) i).2 t :=
    fun t => (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hcomp t)
  have hpos : HasDerivAt (fun u' => (blockPath b (coreRadius b.δ N*u'/bumpW b.δ N) i).1)
      ((coreRadius b.δ N/bumpW b.δ N) • (field b.δ b.σ (blockPath b (coreRadius b.δ N*u/bumpW b.δ N)) i).1) u :=
    HasDerivAt.scomp (h := fun u' : ℝ => coreRadius b.δ N*u'/bumpW b.δ N) u (hfst (coreRadius b.δ N*u/bumpW b.δ N)) hlin
  have hvel : HasDerivAt (fun u' => (blockPath b (coreRadius b.δ N*u'/bumpW b.δ N) i).2)
      ((coreRadius b.δ N/bumpW b.δ N) • (field b.δ b.σ (blockPath b (coreRadius b.δ N*u/bumpW b.δ N)) i).2) u :=
    HasDerivAt.scomp (h := fun u' : ℝ => coreRadius b.δ N*u'/bumpW b.δ N) u (hsnd (coreRadius b.δ N*u/bumpW b.δ N)) hlin
  constructor
  · have h := hpos.const_smul (coreRadius b.δ N)⁻¹
    convert h using 1
    show (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).2 =
      (coreRadius b.δ N)⁻¹ • ((coreRadius b.δ N/bumpW b.δ N) • (blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).2)
    rw [smul_smul, show (coreRadius b.δ N)⁻¹ * (coreRadius b.δ N/bumpW b.δ N) = (bumpW b.δ N)⁻¹ by
      field_simp]
  · have h := hvel.const_smul (bumpW b.δ N)⁻¹
    convert h using 1
    show (coreRadius b.δ N/(bumpW b.δ N)^2) • force b.δ b.σ (blockPath b (coreRadius b.δ N*u/bumpW b.δ N)) i =
      (bumpW b.δ N)⁻¹ • ((coreRadius b.δ N/bumpW b.δ N) • force b.δ b.σ (blockPath b (coreRadius b.δ N*u/bumpW b.δ N)) i)
    rw [smul_smul, show (bumpW b.δ N)⁻¹ * (coreRadius b.δ N/bumpW b.δ N) = coreRadius b.δ N/(bumpW b.δ N)^2 by
      field_simp]

end RepulsiveChaos
