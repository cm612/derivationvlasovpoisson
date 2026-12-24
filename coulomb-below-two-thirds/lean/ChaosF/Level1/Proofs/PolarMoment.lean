module
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Metric
open CoulombCutoff (Pos)
open scoped ENNReal
namespace ChaosF.Proofs

/-- A homogeneous multilinear test separates into a radial moment and an angular vector.
The input is the exact value on positive dilations of unit vectors, not an unproved
polar formula specific to the radial field. -/
theorem polar_multilinear_moment (D : Pos→Pos) (k : ℝ→ℝ) (j : ℕ)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j=>Pos) ℝ)
    (hD : ∀ r>0,∀ w : Pos,‖w‖=1→D (r • w)=k r • w) :
    (∫ x,L (fun _=>x) • D x) =
      (∫ r in Ioi (0:ℝ),r^(j+2)*k r) •
        ∫ w : sphere (0:Pos) 1,L (fun _=>w.val) • w.val ∂(volume : Measure Pos).toSphere := by
  let f (x : Pos) := L (fun _=>x) • D x
  let μ := (volume : Measure Pos).toSphere
  let ν := Measure.volumeIoiPow (Module.finrank ℝ Pos-1)
  let F (p : sphere (0:Pos) 1 × Ioi (0:ℝ)) := f (p.2.val • p.1.val)
  have hpolar : ∫ x,f x = ∫ p,F p ∂μ.prod ν := by
    calc ∫ x,f x = ∫ x : ({(0:Pos)}ᶜ : Set Pos),f x.val ∂((volume : Measure Pos).comap Subtype.val) := by
            rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
      _ = _ := by
        have h := (volume : Measure Pos).measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) F
        have he : (fun x : ({(0:Pos)}ᶜ : Set Pos)=>F (homeomorphUnitSphereProd Pos x))=fun x=>f x.val := by
          funext x
          have hx : x.val≠0 := fun h=>x.property (by rw [h]; exact mem_singleton _)
          simp [F,smul_smul,norm_ne_zero_iff.mpr hx]
        rw [he] at h
        exact h
  let g (r : Ioi (0:ℝ)) := r.val^j*k r.val
  let H (w : sphere (0:Pos) 1) := L (fun _=>w.val) • w.val
  have hF : F = fun p=>g p.2 • H p.1 := by
    funext p
    have hr : 0<p.2.val := p.2.property
    have hw : ‖p.1.val‖=1 := mem_sphere_zero_iff_norm.mp p.1.property
    have hL : L (fun _=>p.2.val • p.1.val)=p.2.val^j*L (fun _=>p.1.val) := by
      simpa [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
        L.map_smul_univ (fun _=>p.2.val) (fun _=>p.1.val)
    simp only [F,f,g,H,hD _ hr _ hw,hL,smul_smul]
    congr 1;ring
  have hrad : ∫ r,g r ∂ν = ∫ r in Ioi (0:ℝ),r^(j+2)*k r := by
    unfold ν
    rw [show Module.finrank ℝ Pos-1=2 by simp [finrank_euclideanSpace_fin]]
    simp only [Measure.volumeIoiPow,ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul]
    · rw [integral_subtype_comap measurableSet_Ioi (fun a=>Real.toNNReal (a^2) • (a^j*k a))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change (r^2).toNNReal • (r^j*k r)=r^(j+2)*k r
      rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _),smul_eq_mul,pow_add]
      ring
    · exact (measurable_subtypeVal.pow_const _).real_toNNReal
  change ∫ x,f x = _
  rw [hpolar,hF,←integral_prod_swap]
  change (∫ p : Ioi (0:ℝ) × sphere (0:Pos) 1,g p.1 • H p.2 ∂ν.prod μ)=_
  rw [integral_prod_smul,hrad]

theorem polar_even_moment (D : Pos→Pos) (j : ℕ) (hj : Even j)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j=>Pos) ℝ)
    (hodd : ∀ x,D (-x)=-D x) :
    ∫ x,L (fun _=>x) • D x=0 := by
  let f (x : Pos) := L (fun _=>x) • D x
  have hneg (x : Pos) : f (-x)=-f x := by
    have hL : L (fun _=>-x)=L (fun _=>x) := by
      simpa [neg_one_smul,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,hj.neg_one_pow] using
        L.map_smul_univ (fun _=>(-1:ℝ)) (fun _=>x)
    simp [f,hodd,hL]
  have hchange := integral_neg_eq_self f (volume : Measure Pos)
  simp_rw [hneg,integral_neg] at hchange
  change ∫ x,f x=0
  have hh : (2:ℝ) • (∫ x,f x)=0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hchange.symm
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

end ChaosF.Proofs
