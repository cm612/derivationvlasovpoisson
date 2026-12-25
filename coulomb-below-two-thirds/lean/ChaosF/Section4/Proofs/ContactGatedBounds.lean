module
public import ChaosF.Section4.Proofs.ContactEnvelopeSum
public import ChaosF.Section4.Proofs.ContactTransportSum
public import ChaosF.Section4.Proofs.ContactJumpSum

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

/-- The exact switched test on a step, with the speed multiplier in
normalized units. -/
noncomputable def contactGateFactor {n : ℕ} (B V₀ V₁ r : ℝ) (t : Fin n→ℝ) (y : Fin n→Pos) :
    Fin n → ℝ×Phase → ℝ := fun j p=>contact_factor (contactEnvelope B V₀ V₁) r (t j) (y j) p.1 p.2

/-- Quantitative analytic inputs of the signed scalar work estimate for
the test built from the contacts in one speed class. -/
structure ContactGateBounds {n : ℕ} (s t : Fin n→ℝ) (F : Fin n→ℝ×Phase→ℝ)
    (tf G K X D : ℝ) : Prop where
  smooth : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j)
  positive : ∀ j u z,0≤F j (u,z)
  test : Work.Test tf (contact_test s t F) (Finset.univ.image s ∪ Finset.univ.image t)
  bound : ∀ u x v, contact_test s t F u (x,v)≤G
  velocity : ∀ q≤3,∀ u x v, ‖iteratedFDeriv ℝ q (fun w=>contact_test s t F u (x,w)) v‖≤K^q*G
  spatial : ∀ u x v,‖fderiv ℝ (fun x=>Work.Ag (contact_test s t F) u x v) x‖≤X*G
  transport : ∀ u, u∉Finset.univ.image s ∪ Finset.univ.image t →
    ∀ x v,‖Work.DHg (contact_test s t F) u x v‖≤D*G
  jump : ∀ u x v,∀ j∈(contactRight s t u \ contactLeft s t u)∪(contactLeft s t u \ contactRight s t u),
    ‖iteratedFDeriv ℝ 2 (fun w=>F j (u,(x,w))) v‖≤K^2*F j (u,(x,v))

theorem contact_gate_bounds {n N : ℕ} (hN : 1≤N) (hL : 40≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10)
    (B V₀ V₁ a r M tf : ℝ) (ha : 0≤a) (hr : 0<r) (hM : 1≤M) (v₀ : Pos)
    (hclass : SpeedClass N B V₀ V₁ v₀)
    (s t : Fin n→ℝ) (y : Fin n→Pos) (hT : ContactTubes t y a (20*r) M V₀ V₁)
    (hwin : ∀ j,0≤s j ∧ s j≤t j ∧ t j≤tf ∧ t j-s j≤a) :
    let G := 21168*M*logScale N^12
    let A := 6/B
    let L := a/r
    ContactGateBounds s t (contactGateFactor B V₀ V₁ r t y) tf G
      (A+6*L) ((36*L+6*A)*r⁻¹) (72*r⁻¹*L+12*r⁻¹*A) := by
  dsimp only
  let γ := contactEnvelope B V₀ V₁
  let F := contactGateFactor B V₀ V₁ r t y
  let g := contact_test s t F
  let G := 21168*M*logScale N^12
  let A := 6/B
  let L := a/r
  have hB : 0<B := zero_lt_one.trans_le (contact_speed_parameters N (by linarith) B V₀ V₁ v₀ hclass).1
  have hA : 0≤A := by unfold A; positivity
  have hL' : 0≤L := div_nonneg ha hr.le
  have hγ : ContDiff ℝ (⊤ : ℕ∞) γ := contact_speed_scaled_smooth _ _ _
  have hγ0 : ∀ v,0≤γ v := contact_speed_scaled_nonneg _ _ _
  have hγ' : ∀ q≤3,∀ v, ‖iteratedFDeriv ℝ q γ v‖≤A^q*γ v :=
    fun q hq v=>contact_speed_scaled_vel _ _ _ hB q hq v
  have hγ1 : ∀ v,‖fderiv ℝ γ v‖≤A*γ v := by
    intro v
    simpa using hγ' 1 (by omega) v
  have hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j) := fun j=>contact_factor_smooth γ hγ r (t j) (y j)
  have htime (u : ℝ) (j : Fin n) (hs : s j≤u) (ht : u≤t j) : |r⁻¹*(t j-u)|≤L := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (sub_nonneg.mpr ht))]
    unfold L
    rw [div_eq_mul_inv,mul_comm r⁻¹]
    exact mul_le_mul_of_nonneg_right (by linarith [(hwin j).2.2.2]) (inv_nonneg.mpr hr.le)
  have hG (u : ℝ) (x v : Pos) : g u (x,v)≤G := by
    have he := contact_envelope_sum hN hL hn B V₀ V₁ a r M hr hM v₀ hclass t y hT u x v
      (contactRight s t u) (fun _=>1) (fun j hj=>⟨by norm_num,le_rfl⟩) (by
        intro j hj _
        have h := Finset.mem_filter.mp hj
        exact ⟨h.2.2.le,by linarith [h.2.1,(hwin j).2.2.2]⟩)
    simpa [g,F,contactGateFactor,contact_factor,contact_test,contactRight,contact_spatial,γ,Finset.mul_sum,G] using he
  refine ⟨hF,fun j u z=>mul_nonneg (hγ0 z.2) (cbBetaVec_pos _).le,
    contact_test_regular s t F tf hF (fun j=>⟨(hwin j).1,(hwin j).2.1.trans (hwin j).2.2.1⟩)
      (fun j=>⟨(hwin j).1.trans (hwin j).2.1,(hwin j).2.2.1⟩),
    hG,?_,?_,?_,?_⟩
  · intro q hq u x v
    exact (contact_test_vel s t y γ A r L hA hL' hγ hγ0 hγ' u (fun j hs ht=>htime u j hs ht.le)
      x v q hq).trans (mul_le_mul_of_nonneg_left (hG u x v) (by positivity))
  · intro u x v
    have he := contact_test_XAg_bound s t y γ A r L hA hL' hγ hγ0 hγ1 u (fun j hs ht=>htime u j hs ht.le) x v
    change ‖fderiv ℝ (fun x=>Work.Ag g u x v) x‖≤(36*L+6*A)* |r⁻¹| *g u (x,v) at he
    rw [abs_of_nonneg (inv_nonneg.mpr hr.le)] at he
    exact he.trans
      (mul_le_mul_of_nonneg_left (hG u x v) (by positivity))
  · intro u hu x v
    have hu' : ∀ j,s j≠u ∧ t j≠u := by
      intro j
      exact ⟨fun h=>hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩)),
        fun h=>hu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩))⟩
    have he := contact_test_DHg_bound s t y γ A r L hA hL' hγ hγ0 hγ1 u hu'
      (fun j hs ht=>htime u j hs ht.le) x v
    change ‖Work.DHg g u x v‖≤(72* |r⁻¹| *L+12* |r⁻¹| *A)*g u (x,v) at he
    rw [abs_of_nonneg (inv_nonneg.mpr hr.le)] at he
    exact he.trans
      (mul_le_mul_of_nonneg_left (hG u x v) (by positivity))
  · intro u x v j hj
    have hwindow : s j≤u ∧ u≤t j := by
      rcases Finset.mem_union.mp hj with hh|hh
      · obtain ⟨h,ht⟩ := (contact_insert_mem s t u j).mp (by simpa only [Finset.mem_sdiff] using hh)
        exact ⟨h.le,ht.le⟩
      · obtain ⟨h,hs⟩ := (contact_remove_mem s t u j).mp (by simpa only [Finset.mem_sdiff] using hh)
        exact ⟨hs.le,h.ge⟩
    have hb : ContDiff ℝ (⊤ : ℕ∞) (fun v=>contact_spatial r (t j) (y j) u (x,v)) := by
      unfold contact_spatial
      exact cbBetaVec_smooth.comp (by fun_prop)
    exact cb_relative_mul γ (fun v=>contact_spatial r (t j) (y j) u (x,v)) A (6*L) hA (by positivity)
      hγ hb hγ0 (fun _=>(cbBetaVec_pos _).le) hγ'
      (fun q hq w=>(contact_spatial_vel r (t j) u (y j) x w q hq).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (htime u j hwindow.1 hwindow.2) (by norm_num)) _) (cbBetaVec_pos _).le))
      2 (by omega) v

end ChaosF.Proofs
