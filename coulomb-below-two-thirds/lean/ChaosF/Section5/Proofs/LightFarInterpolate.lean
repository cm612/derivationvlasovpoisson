module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightFarShellEvent
public import ChaosF.Section5.Proofs.LightFarShellLip

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Slow-shell interpolation uses the actual reference path only on
the slow support. No uniform Lipschitz-in-time assertion about
unbounded absolute velocities is required. -/
theorem light_far_slow_interpolate {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (hε : 0<E.ε N) {h b : ℝ} (hh : 0<h) (hh1 : h≤1)
    (hb : b∈paddedWindow E.T pad) (hc : b-h∈paddedWindow E.T pad)
    (k : ℕ) (hy : h≤lightFarRadius k)
    (D : ℝ) (hD : 0<D)
    (hLip : ∀ x x' : Pos,‖x-x'‖≤lightFarRadius k/4→
        ‖lightFarShell χ (E.K N) h k x-lightFarShell χ (E.K N) h k x'‖≤D*‖x-x'‖/(lightFarRadius k)^3)
    (hsmall : (1+logScale N^2+Cf)*lightMesh N≤lightFarRadius k/4)
    (u : ℝ) (hu : u∈Icc (b-h) b) (x : Pos) (hx : ‖x‖≤(N:ℝ)^2) (w : Config N) :
    let y := lightFarRadius k
    let μ := RepulsiveChaos.markLaw E.f b
    let A := lightFarSlow (N:=N) χ E h b k u x
    ∃ γ : LightFarKey N,‖x-γ.1.val‖≤lightMesh N ∧
      let A' := lightFarSlow (N:=N) χ E h b k (lightTimeGrid b h (N^10) γ.2) γ.1.val
      ‖(∑ j : Fin N,(A (w j)-∫ z,A z ∂μ))-
        (∑ j : Fin N,(A' (w j)-∫ z,A' z ∂μ))‖≤
        2*D*(1+logScale N^2+Cf)*lightMesh N/y^3 := by
  intro y μ A
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData b hb).1
  have hq : 0<charge N := by unfold charge; positivity
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hCf := hE.data.C_pos
  have hm : 0<N^10 := by positivity
  obtain ⟨x',hx',hxx⟩ := light_grid_cover N hN x hx
  obtain ⟨j,huj⟩ := light_time_grid_cover b h hh (N^10) hm u hu
  let γ : LightFarKey N := (⟨x',hx'⟩,j)
  refine ⟨γ,hxx,?_⟩
  let v := lightTimeGrid b h (N^10) j
  let A' := lightFarSlow (N:=N) χ E h b k v x'
  have hv := light_time_grid_mem b h hh (N^10) hm j
  have htime : |u-v|≤lightMesh N := by
    refine huj.trans ?_
    rw [light_mesh_eq N hN]
    push_cast
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hh1
  have hA := light_far_slow_facts hχ hE hN hε hh hh1 hb hc hu k hy x
  have hA' := light_far_slow_facts hχ hE hN hε hh hh1 hb hc hv k hy x'
  have hi : Integrable A μ :=
    (integrable_const (4*charge N/y^2)).mono' hA.1.aestronglyMeasurable (ae_of_all _ hA.2.1)
  have hi' : Integrable A' μ :=
    (integrable_const (4*charge N/y^2)).mono' hA'.1.aestronglyMeasurable (ae_of_all _ hA'.2.1)
  let e := charge N*D*(1+logScale N^2+Cf)*lightMesh N/y^3
  have he : 0≤e := by unfold e; positivity [light_mesh_pos N hN,light_far_radius_pos k]
  have hdiff (z : Phase) : ‖A z-A' z‖≤e := by
    by_cases hz : ‖z.2‖≤logScale N^2
    · have hp := light_path_lipschitz hE hh hh1 hb hc z u v hu hv
      have hp' := hp.trans (mul_le_mul (add_le_add hz le_rfl) htime (abs_nonneg _) (by positivity))
      have heq : (x-(E.φ u b z).1)-(x'-(E.φ v b z).1)=
          (x-x')-((E.φ u b z).1-(E.φ v b z).1) := by abel
      have hsep : ‖(x-(E.φ u b z).1)-(x'-(E.φ v b z).1)‖≤(1+logScale N^2+Cf)*lightMesh N := by
        rw [heq]
        exact (norm_sub_le _ _).trans (by nlinarith only [hxx,hp'])
      have h := hLip (x-(E.φ u b z).1) (x'-(E.φ v b z).1) (hsep.trans hsmall)
      unfold A A' lightFarSlow
      rw [if_pos hz,if_pos hz,←smul_sub,norm_smul,Real.norm_of_nonneg hq.le]
      refine (mul_le_mul_of_nonneg_left h hq.le).trans ?_
      unfold e
      calc
        _ ≤ charge N*(D*((1+logScale N^2+Cf)*lightMesh N)/y^3) := by have hy0 := light_far_radius_pos k; gcongr
        _ = _ := by ring
    · simpa [A,A',lightFarSlow,hz] using he
  have h := light_centred_grid_error μ A A' hi hi' e he hdiff w
  refine h.trans_eq ?_
  unfold e charge
  field_simp [hNR.ne'] <;> ring

end ChaosF.Proofs
