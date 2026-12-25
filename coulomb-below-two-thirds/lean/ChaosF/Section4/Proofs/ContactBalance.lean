module
public import ChaosF.Section4.Proofs.ContactHessian

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Topology
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

/-- For a transported spatial factor, differentiation in the velocity
variable includes the remaining flight time. -/
theorem contact_spatial_Ag (r t u : ℝ) (y x v d : Pos) :
    Work.Ag (contact_spatial r t y) u x v d =
      fderiv ℝ cbBetaVec (r⁻¹ • (x+(t-u)•v-y)) ((r⁻¹*(t-u)) • d) := by
  let L : Pos →L[ℝ] Pos := (r⁻¹*(t-u)) • ContinuousLinearMap.id ℝ Pos
  let a := r⁻¹ • (x-y)
  have he : (fun w => contact_spatial r t y u (x,w)) = fun w => cbBetaVec (a+L w) := by
    funext w
    unfold contact_spatial a
    congr 1
    simp [L,smul_sub,smul_add,mul_smul]
    abel
  have hv : a+L v = r⁻¹ • (x+(t-u)•v-y) := by
    simp [a,L,smul_sub,smul_add,mul_smul]; abel
  unfold Work.Ag
  rw [he,contact_fderiv_affine cbBetaVec cbBetaVec_smooth,hv]
  rfl

theorem contact_spatial_path_deriv (X V : ℝ → Pos) (A : Pos)
    (u r t : ℝ) (y : Pos) (hx : HasDerivAt X (V u) u) (hv : HasDerivAt V A u) :
    HasDerivAt (fun w => contact_spatial r t y w (X w,V w))
      (Work.Ag (contact_spatial r t y) u (X u) (V u) A) u := by
  have ht := (hasDerivAt_id u).const_sub t
  have hq := (hx.add (ht.smul hv)).sub_const y |>.const_smul r⁻¹
  have he : r⁻¹ • (V u + ((-1 : ℝ) • V u + (t-u) • A) - 0) = (r⁻¹*(t-u)) • A := by
    simp [mul_smul]
  have hq' : HasDerivAt (fun w => r⁻¹ • (X w+(t-w)•V w-y)) ((r⁻¹*(t-u)) • A) u := by
    convert hq using 1 <;> try rfl
    rw [← smul_smul]
    congr 1
    simp only [id_eq,neg_one_smul]
    abel
  have hb := ((cbBetaVec_smooth.differentiable (by simp)).differentiableAt
    (x := r⁻¹ • (X u+(t-u)•V u-y))).hasFDerivAt.comp_hasDerivAt u hq'
  rw [contact_spatial_Ag]
  exact hb

theorem contact_factor_path_deriv (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (X V : ℝ → Pos) (A : Pos) (u r t : ℝ) (y : Pos)
    (hx : HasDerivAt X (V u) u) (hv : HasDerivAt V A u) :
    HasDerivAt (fun w => γ (V w)*contact_spatial r t y w (X w,V w))
      (Work.Ag (fun w z => γ z.2*contact_spatial r t y w z) u (X u) (V u) A) u := by
  have hg := ((hγ.differentiable (by simp)).differentiableAt (x := V u)).hasFDerivAt.comp_hasDerivAt u hv
  have hs := contact_spatial_path_deriv X V A u r t y hx hv
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun v => contact_spatial r t y u (X u,v)) := by
    unfold contact_spatial
    exact cbBetaVec_smooth.comp (by fun_prop)
  convert hg.mul hs using 1 <;> try rfl
  unfold Work.Ag
  rw [fderiv_fun_mul ((hγ.differentiable (by simp)) _) ((hsm.differentiable (by simp)) _)]
  simp [Work.Ag,smul_eq_mul]
  ring

theorem contact_Ag_along_continuous (F : ℝ × Phase → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (X V A : ℝ → Pos) (S : Set ℝ)
    (hX : ContinuousOn X S) (hV : ContinuousOn V S) (hA : ContinuousOn A S) :
    ContinuousOn (fun w => Work.Ag (fun u z => F (u,z)) w (X w) (V w) (A w)) S := by
  let G := fun p : ℝ × Phase => Work.Ag (fun u z => F (u,z)) p.1 p.2.1 p.2.2
  have hG : Continuous G := (contact_Ag_smooth F hF).continuous
  have hpath : ContinuousOn (fun w => (w,(X w,V w))) S := continuousOn_id.prodMk (hX.prodMk hV)
  have hc : ContinuousOn (G ∘ fun w => (w,(X w,V w))) S := hG.comp_continuousOn hpath
  exact hc.clm_apply hA

set_option maxHeartbeats 500000 in
/-- Exact balance for each contact on its active window. The conditions
include shortened windows and contacts at the initial or final time. -/
theorem contact_factor_ftc (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (X V A : ℝ → Pos) (r t p q tf : ℝ) (y : Pos)
    (hp : 0≤p) (hpq : p≤q) (hq : q≤tf)
    (hX : ∀ w ∈ Icc 0 tf, HasDerivWithinAt X (V w) (Icc 0 tf) w)
    (hV : ∀ w ∈ Icc 0 tf, HasDerivWithinAt V (A w) (Icc 0 tf) w)
    (hA : ContinuousOn A (Icc 0 tf)) :
    γ (V q)*contact_spatial r t y q (X q,V q) - γ (V p)*contact_spatial r t y p (X p,V p) =
      ∫ u in p..q, Work.Ag (fun w z => γ z.2*contact_spatial r t y w z) u (X u) (V u) (A u) := by
  have hx : ContinuousOn X (Icc 0 tf) := fun w hw => (hX w hw).continuousWithinAt
  have hv : ContinuousOn V (Icc 0 tf) := fun w hw => (hV w hw).continuousWithinAt
  have hpath : ContinuousOn (fun w => (w,(X w,V w))) (Icc 0 tf) :=
    continuousOn_id.prodMk (hx.prodMk hv)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => γ p.2.2*contact_spatial r t y p.1 p.2) :=
    contact_factor_smooth γ hγ r t y
  have hsub : Icc p q ⊆ Icc 0 tf := fun w hw => ⟨hp.trans hw.1,hw.2.trans hq⟩
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun w => γ (V w)*contact_spatial r t y w (X w,V w))
    (f' := fun u => Work.Ag (fun w z => γ z.2*contact_spatial r t y w z) u (X u) (V u) (A u))
    hpq ?_ ?_ ?_).symm
  · exact (hF.continuous.comp_continuousOn hpath).mono hsub
  · intro w hw
    have hw' := hsub (Ioo_subset_Icc_self hw)
    have hN : Icc 0 tf ∈ 𝓝 w := Icc_mem_nhds (hp.trans_lt hw.1) (hw.2.trans_le hq)
    exact contact_factor_path_deriv γ hγ X V (A w) w r t y
      ((hX w hw').hasDerivAt hN) ((hV w hw').hasDerivAt hN)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    have hc := contact_Ag_along_continuous
      (fun p : ℝ × Phase => γ p.2.2*contact_spatial r t y p.1 p.2) hF X V A (Icc 0 tf) hx hv hA
    exact hc.mono hsub

end ChaosF.Proofs
