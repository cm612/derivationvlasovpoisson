module
public import ChaosF.Section4.Proofs.ContactWeightedTransport
public import ChaosF.Section4.Proofs.ContactGateEndpoint

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

noncomputable def contactBlockStart {n : ℕ} (a : ℝ) (t : Fin n→ℝ) : Fin n→ℝ := fun j=>max 0 (t j-a)
noncomputable def contactBlockTheta {n : ℕ} (a : ℝ) (t : Fin n→ℝ) : Fin n→ℝ→ℝ :=
  fun j u=>contactActivation ((t j-u)/a)
noncomputable def contactBlockFactor {n : ℕ} (B V₀ V₁ a r : ℝ) (t : Fin n→ℝ) (y : Fin n→Pos) :
    Fin n→ℝ×Phase→ℝ :=
  contactWeightedFactor (contactBlockTheta a t) (contactEnvelope B V₀ V₁) r t y

theorem contact_block_windows {n : ℕ} (a tf : ℝ) (ha : 0<a) (t : Fin n→ℝ)
    (ht : ∀ j,t j∈Icc 0 tf) (j : Fin n) :
    0≤contactBlockStart a t j ∧ contactBlockStart a t j≤t j ∧ t j≤tf ∧ t j-contactBlockStart a t j≤a := by
  unfold contactBlockStart
  exact ⟨le_max_left _ _,max_le (ht j).1 (by linarith),(ht j).2,by linarith [le_max_right 0 (t j-a)]⟩

theorem contact_block_theta_deriv {n : ℕ} (a : ℝ) (ha : 0<a) (t : Fin n→ℝ) (Cθ : ℝ)
    (hθ : ∀ x,|deriv contactActivation x|≤Cθ) (j : Fin n) (u : ℝ) :
    |deriv (contactBlockTheta a t j) u|≤Cθ/a := by
  unfold contactBlockTheta
  rw [(contact_activation_scaled (t j) a ha).2 u,abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr ha.le)]
  exact (mul_le_mul_of_nonneg_left (hθ _) (inv_nonneg.mpr ha.le)).trans_eq (by ring)

structure ContactBlockBounds {n : ℕ} (s t : Fin n→ℝ) (F : Fin n→ℝ×Phase→ℝ)
    (tf G K X D A : ℝ) : Prop where
  smooth : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j)
  positive : ∀ j u z,0≤F j (u,z)
  test : Work.Test tf (contact_test s t F) (Finset.univ.image s ∪ Finset.univ.image t)
  velocity : ∀ q≤3,∀ u x v, ‖iteratedFDeriv ℝ q (fun w=>contact_test s t F u (x,w)) v‖≤K^q*G
  spatial : ∀ u x v,‖fderiv ℝ (fun x=>Work.Ag (contact_test s t F) u x v) x‖≤X*G
  transport : ∀ u,u∉Finset.univ.image s ∪ Finset.univ.image t →
    ∀ x v,‖Work.DHg (contact_test s t F) u x v‖≤D*G
  insert : ∀ u x v,∀ j∈contactRight s t u \ contactLeft s t u,
    ‖iteratedFDeriv ℝ 2 (fun w=>F j (u,(x,w))) v‖≤K^2*F j (u,(x,v))
  remove : ∀ u x v,∀ j∈contactLeft s t u \ contactRight s t u,
    ‖iteratedFDeriv ℝ 2 (fun w=>F j (u,(x,w))) v‖≤A^2*F j (u,(x,v))

theorem contact_block_bounds {n N : ℕ} (hN : 1≤N) (hL : 40≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10) (B V₀ V₁ a r M tf Cθ : ℝ) (ha : 0<a) (hr : 0<r) (hM : 1≤M)
    (hCθ : 0≤Cθ) (hθ' : ∀ x,|deriv contactActivation x|≤Cθ) (v₀ : Pos)
    (hclass : SpeedClass N B V₀ V₁ v₀) (t : Fin n→ℝ) (y : Fin n→Pos) (ht : ∀ j,t j∈Icc 0 tf)
    (hT : ContactTubes t y a (20*r) M V₀ V₁) :
    let G := 21168*M*logScale N^12
    let A := 6/B
    let L := a/r
    ContactBlockBounds (contactBlockStart a t) t (contactBlockFactor B V₀ V₁ a r t y) tf G
      (A+6*L) ((36*L+6*A)*r⁻¹) (Cθ/a*(A+6*L)^2+72*r⁻¹*L+12*r⁻¹*A) A := by
  dsimp only
  let γ := contactEnvelope B V₀ V₁
  let θ := contactBlockTheta a t
  let s := contactBlockStart a t
  let F := contactBlockFactor B V₀ V₁ a r t y
  let G := 21168*M*logScale N^12
  let A := 6/B
  let L := a/r
  have hB : 0<B := zero_lt_one.trans_le (contact_speed_parameters N (by linarith) B V₀ V₁ v₀ hclass).1
  have hA : 0≤A := by unfold A; positivity
  have hL' : 0≤L := div_nonneg ha.le hr.le
  have hγ : ContDiff ℝ (⊤ : ℕ∞) γ := contact_speed_scaled_smooth _ _ _
  have hγ0 : ∀ v,0≤γ v := contact_speed_scaled_nonneg _ _ _
  have hγ' : ∀ q≤3,∀ v,‖iteratedFDeriv ℝ q γ v‖≤A^q*γ v := fun q hq v=>contact_speed_scaled_vel _ _ _ hB q hq v
  have hγ1 : ∀ v,‖fderiv ℝ γ v‖≤A*γ v := by intro v; simpa using hγ' 1 (by omega) v
  have hθ : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (θ j) := fun j=>(contact_activation_scaled (t j) a ha).1
  have hθ0 : ∀ j u,0≤θ j u ∧ θ j u≤1 := fun j u=>contact_activation_range _
  have hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j) := contact_weighted_smooth θ hθ γ hγ r t y
  have hwin := contact_block_windows a tf ha t ht
  have htime (u : ℝ) (j : Fin n) (hs : s j≤u) (ht' : u≤t j) : |r⁻¹*(t j-u)|≤L := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (sub_nonneg.mpr ht'))]
    unfold L; rw [div_eq_mul_inv,mul_comm r⁻¹]
    exact mul_le_mul_of_nonneg_right (by linarith [(hwin j).2.2.2]) (inv_nonneg.mpr hr.le)
  have htime' (u : ℝ) (j : Fin n) (hj : j∈contactRight s t u) : |r⁻¹*(t j-u)|≤L := by
    obtain ⟨_,hs,ht⟩ := Finset.mem_filter.mp hj
    exact htime u j hs ht.le
  have hG (u : ℝ) (x v : Pos) : contact_test s t F u (x,v)≤G := by
    have he := contact_envelope_sum hN hL hn B V₀ V₁ a r M hr hM v₀ hclass t y hT u x v
      (contactRight s t u) (fun j=>θ j u) (fun j _=>hθ0 j u) (by
        intro j hj _; have h := Finset.mem_filter.mp hj
        exact ⟨h.2.2.le,by linarith [h.2.1,(hwin j).2.2.2]⟩)
    simpa [F,contactBlockFactor,contactWeightedFactor,contact_factor,contact_test,contactRight,contact_spatial,γ,θ,Finset.mul_sum,G,mul_left_comm] using he
  have hG₀ (u : ℝ) (x v : Pos) : contact_test s t (fun j p=>contact_factor γ r (t j) (y j) p.1 p.2) u (x,v)≤G := by
    have he := contact_envelope_sum hN hL hn B V₀ V₁ a r M hr hM v₀ hclass t y hT u x v
      (contactRight s t u) (fun _=>1) (fun j _=>⟨by norm_num,le_rfl⟩) (by
        intro j hj _; have h := Finset.mem_filter.mp hj
        exact ⟨h.2.2.le,by linarith [h.2.1,(hwin j).2.2.2]⟩)
    simpa [contact_factor,contact_test,contactRight,contact_spatial,γ,Finset.mul_sum,G] using he
  refine ⟨hF,fun j u z=>mul_nonneg (hθ0 j u).1 (mul_nonneg (hγ0 z.2) (cbBetaVec_pos _).le),
    contact_test_regular s t F tf hF (fun j=>⟨(hwin j).1,(hwin j).2.1.trans (hwin j).2.2.1⟩) (fun j=>ht j),?_,?_,?_,?_,?_⟩
  · intro q hq u x v
    exact (contact_weighted_vel_sum θ hθ γ A r L hA hL' hγ hγ0 hγ' s t y u (fun j=>(hθ0 j u).1)
      (htime' u) x v q hq).trans (mul_le_mul_of_nonneg_left (hG u x v) (by positivity))
  · intro u x v
    have he := contact_weighted_XAg_sum θ hθ γ A r L hA hL' hγ hγ0 hγ1 s t y u
      (fun j=>(hθ0 j u).1) (htime' u) x v
    rw [abs_of_nonneg (inv_nonneg.mpr hr.le)] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hG u x v) (by positivity))
  · intro u hu x v
    have hu' : ∀ j,s j≠u ∧ t j≠u := by
      intro j
      exact ⟨fun h=>hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩)),
        fun h=>hu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩))⟩
    have he := contact_weighted_DHg_sum θ hθ γ A r L (Cθ/a) hA hL' (div_nonneg hCθ ha.le) hγ hγ0 hγ' s t y u hu'
      (fun j=>hθ0 j u) (fun j=>contact_block_theta_deriv a ha t Cθ hθ' j u) (htime' u) x v
    rw [abs_of_nonneg (inv_nonneg.mpr hr.le)] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hG₀ u x v) (by positivity))
  · intro u x v j hj
    obtain ⟨hs,ht'⟩ := (contact_insert_mem s t u j).mp (by simpa only [Finset.mem_sdiff] using hj)
    exact contact_weighted_vel_one θ γ A r L hA hL' hγ hγ0 hγ' t y j u (hθ0 j u).1 (htime u j hs.le ht'.le) x v 2 (by omega)
  · intro u x v j hj
    obtain ⟨ht',hs⟩ := (contact_remove_mem s t u j).mp (by simpa only [Finset.mem_sdiff] using hj)
    have he : |r⁻¹*(t j-u)|≤(0:ℝ) := by simp [ht']
    simpa [A,F,contactBlockFactor,θ,γ] using contact_weighted_vel_one θ γ A r 0 hA le_rfl hγ hγ0 hγ' t y j u (hθ0 j u).1 he x v 2 (by omega)

end ChaosF.Proofs
