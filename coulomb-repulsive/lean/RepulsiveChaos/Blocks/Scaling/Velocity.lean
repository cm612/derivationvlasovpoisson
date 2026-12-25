module
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Blocks.Scaling.Force
public import RepulsiveChaos.Blocks.Scaling.Paths
public import RepulsiveChaos.Infra.Flow
public import RepulsiveChaos.Infra.ProfileMin

@[expose] public section
namespace RepulsiveChaos
open scoped RepulsiveChaos.MinProfile

open MeasureTheory Set

/-- One pair term of the scaled dynamics: the summand `dimForce p r • relN` equals `(core/W²)·charge·coreForce`. -/
lemma rs_term (δ σ : ℝ) (p : StressParams) (hN : 2 ≤ p.N) (hσ : p.sigma = σ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlam : p.lam = localLambda δ p.N) (X : Pos) (hX : X ≠ 0) :
    dimForce p (‖X‖/coreRadius δ p.N) • (‖X‖⁻¹ • X)
      = ((coreRadius δ p.N/(bumpW δ p.N)^2) * charge p.N) • coreForce (coreRadius δ p.N) σ X := by
  have hrad := coreForce_radial δ σ p.N X hX
  rw [dimForce_scaling δ σ p hN hσ hσ0 hσ1 hlam X]
  conv_rhs => rw [hrad]
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- (RS4) Integrated velocity identity of the full scaled dynamics (change of variables `u = W s/core` in `intervalIntegral.integral_eq_sub_of_hasDerivAt`; continuity of the force along a collision-free path:
`coreForce` is continuous on `Pos`): `full.paths.v t i = full.paths.v 0 i + ∫ u in Icc 0 t, dimAccel p full.paths u i` (with `full.paths.f = 0`), using RS1-RS3. -/
theorem full_vel_ode {N : ℕ} (b : PhysicalBlock N) (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (p : StressParams) (hp : p.N = N) (hsig : p.sigma = b.σ) (hlam : p.lam = localLambda b.δ N) (hT : 0 ≤ p.T) (t : ℝ) (ht : t ∈ Icc 0 p.T) (i : Fin N) :
    (bumpW b.δ N)⁻¹ • (blockPath b (coreRadius b.δ N*t/bumpW b.δ N) i).2 =
      (bumpW b.δ N)⁻¹ • (blockPath b 0 i).2 +
      ∫ u in Icc 0 t, ((∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
        dimForce p (‖(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1-(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1‖/coreRadius b.δ N) •
          ((‖(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1-(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1‖)⁻¹ •
            ((blockPath b (coreRadius b.δ N*u/bumpW b.δ N) i).1-(blockPath b (coreRadius b.δ N*u/bumpW b.δ N) j).1))) : Pos) := by
  subst hp
  obtain ⟨hcont, hdist, _⟩ := blockPath_regular b hg
  have hcf : Continuous (coreForce (coreRadius b.δ p.N) b.σ) :=
    (coreForce_bound (rs_core_pos b.δ p.N hN) hσ hσ').1
  have hgc : Continuous (fun u : ℝ => coreRadius b.δ p.N*u/bumpW b.δ p.N) :=
    (continuous_const.mul continuous_id).div_const _
  have hpos : ∀ k : Fin p.N, Continuous (fun u : ℝ => (blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) k).1) :=
    fun k => continuous_fst.comp ((continuous_apply k).comp (hcont.comp hgc))
  -- pointwise identity: the pair sum is the scaled force
  have hpoint : ∀ u : ℝ, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      dimForce p (‖(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) i).1-(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) j).1‖/coreRadius b.δ p.N) •
        ((‖(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) i).1-(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) j).1‖)⁻¹ •
          ((blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) i).1-(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) j).1))
      = (coreRadius b.δ p.N/(bumpW b.δ p.N)^2) • force b.δ b.σ (blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N)) i := by
    intro u
    have hterm : ∀ j ∈ Finset.univ.filter (fun j => i ≠ j),
        dimForce p (‖(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) i).1-(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) j).1‖/coreRadius b.δ p.N) •
          ((‖(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) i).1-(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) j).1‖)⁻¹ •
            ((blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) i).1-(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) j).1))
        = ((coreRadius b.δ p.N/(bumpW b.δ p.N)^2) * charge p.N) •
          coreForce (coreRadius b.δ p.N) b.σ ((blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) i).1-(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) j).1) := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_filter.mp hj).2
      exact rs_term b.δ b.σ p hN hsig hσ hσ' hlam _
        (sub_ne_zero.mpr (hdist (coreRadius b.δ p.N*u/bumpW b.δ p.N) i j hij))
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.filter_ne, force, CoulombCutoff.particleForce,
      charge, smul_smul]
  -- the force is continuous in time along the path
  have hsumC : Continuous (fun u : ℝ => ∑ j ∈ Finset.univ.erase i,
      coreForce (coreRadius b.δ p.N) b.σ ((blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) i).1-(blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N) j).1)) :=
    continuous_finsetSum _ (fun j _ => hcf.comp ((hpos i).sub (hpos j)))
  have hcontF : Continuous (fun u : ℝ => (coreRadius b.δ p.N/(bumpW b.δ p.N)^2) •
      force b.δ b.σ (blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N)) i) := by
    unfold force CoulombCutoff.particleForce
    exact (hsumC.const_smul ((p.N:ℝ)⁻¹)).const_smul (coreRadius b.δ p.N/(bumpW b.δ p.N)^2)
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u' => (bumpW b.δ p.N)⁻¹ • (blockPath b (coreRadius b.δ p.N*u'/bumpW b.δ p.N) i).2)
      ((coreRadius b.δ p.N/(bumpW b.δ p.N)^2) • force b.δ b.σ (blockPath b (coreRadius b.δ p.N*u/bumpW b.δ p.N)) i) u :=
    fun u => (rescaled_paths_deriv b hg u i).2
  have ht0 : 0 ≤ t := ht.1
  rw [setIntegral_congr_fun measurableSet_Icc (fun u _ => hpoint u)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) (hcontF.intervalIntegrable 0 t)]
  simp

end RepulsiveChaos
