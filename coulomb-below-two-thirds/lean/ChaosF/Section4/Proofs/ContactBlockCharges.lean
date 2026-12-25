module
public import ChaosF.Section4.Proofs.ContactBlockBounds
public import ChaosF.Section4.Proofs.ContactBlockMass
public import ChaosF.Section4.Proofs.ContactClassBalance

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_block_endpoints {N n : ℕ} (hN : 1≤N) (hL : 40≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10) (B V₀ V₁ a r M tf : ℝ) (ha : 0<a) (hr : 0<r) (hM : 1≤M)
    (v₀ : Pos) (hclass : SpeedClass N B V₀ V₁ v₀)
    (t : Fin n→ℝ) (y : Fin n→Pos) (ht : ∀ j,t j∈Icc 0 tf)
    (hT : ContactTubes t y a (20*r) M V₀ V₁) (γ : ℝ→Config N) (U : Finset (Fin N))
    (i : Fin n→Fin N) (hc : ∀ j,i j∈U ∧ ‖(γ (t j) (i j)).1-y j‖≤3*r ∧ SpeedClass N B V₀ V₁ (γ (t j) (i j)).2) :
    let s := contactBlockStart a t
    let F := contactBlockFactor B V₀ V₁ a r t y
    contactEndpoint U γ F s≤21168*M*logScale N^12*U.card ∧
      Real.exp (-18)*(n:ℝ)≤contactEndpoint U γ F t := by
  intro s F
  let G := 21168*M*logScale N^12
  have hwin := contact_block_windows a tf ha t ht
  have he (j : Fin n) : F j (t j,γ (t j) (i j))=contactGateFactor B V₀ V₁ r t y j (t j,γ (t j) (i j)) := by
    unfold F contactBlockFactor contactWeightedFactor contactBlockTheta contactGateFactor
    simp [contact_activation_one (show (0:ℝ)≤1/2 by norm_num)]
  have he' (j : Fin n) (l : Fin N) : F j (t j,γ (t j) l)=contactGateFactor B V₀ V₁ r t y j (t j,γ (t j) l) := by
    unfold F contactBlockFactor contactWeightedFactor contactBlockTheta contactGateFactor
    simp [contact_activation_one (show (0:ℝ)≤1/2 by norm_num)]
  refine ⟨?_,?_⟩
  · have h0 (j : Fin n) (l : Fin N) (hs : s j≠0) : F j (s j,γ (s j) l)=0 := by
      have hpos : 0<s j := lt_of_le_of_ne (hwin j).1 (Ne.symm hs)
      have hs' : s j=t j-a := by
        change max 0 (t j-a)=_
        have hp : 0<t j-a := by
          by_contra! h; have he : s j=0 := max_eq_left h; linarith
        exact max_eq_right hp.le
      unfold F contactBlockFactor contactWeightedFactor contactBlockTheta
      rw [show (t j-s j)/a=1 by rw [hs']; field_simp; ring,contact_activation_zero le_rfl,zero_mul]
    have hinit : contactEndpoint U γ F s=∑ j∈Finset.univ.filter (fun j=>s j=0),∑ l∈U,F j (0,γ 0 l) := by
      unfold contactEndpoint
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hs : s j=0
      · simp [hs]
      · simp [hs,h0 j _ hs]
    rw [hinit,Finset.sum_comm]
    have hG (l : Fin N) : ∑ j∈Finset.univ.filter (fun j=>s j=0),F j (0,γ 0 l)≤G := by
      refine (Finset.sum_le_sum (fun j (_:j∈Finset.univ.filter (fun j=>s j=0))=>?_) :
          (∑ j∈Finset.univ.filter (fun j=>s j=0),F j (0,γ 0 l))≤
          ∑ j∈Finset.univ.filter (fun j=>s j=0),contactGateFactor B V₀ V₁ r t y j (0,γ 0 l)).trans ?_
      · exact mul_le_of_le_one_left (mul_nonneg (contact_speed_scaled_nonneg _ _ _ _) (cbBetaVec_pos _).le) (contact_activation_range _).2
      · exact contact_gate_insertion_fiber hN hL hn B V₀ V₁ a r M hr hM v₀ hclass s t y
          (fun j=>⟨(hwin j).2.1,(hwin j).2.2.2⟩) hT 0 (γ 0 l).1 (γ 0 l).2
    exact (Finset.sum_le_sum fun l _=>hG l).trans_eq (by simp [G,nsmul_eq_mul]; ring)
  · unfold contactEndpoint
    simp_rw [he']
    exact contact_gate_endpoint_lower (by linarith) B V₀ V₁ r hr t y γ U i hc

theorem contact_block_free_bound {N n : ℕ} (hN : 2≤N) (hL : 52≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10) (CR Cs : ℝ) (hCR : 1≤CR) (hCs : 0≤Cs)
    (ζ : ℝ→ℝ) (ε : ℝ) (tf : ℝ) (htf : 0≤tf) (γ : ℝ→Config N)
    (hS : Sparse.IsSystem ζ ε Finset.univ 0 tf γ (fun _ _=>0))
    (U : Finset (Fin N)) (hU : (U.card:ℝ)≤CR*likelihoodScale N)
    (hFast : ∀ u∈Icc 0 tf,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖),
      (1+‖(γ u i).2‖)≤Cs*likelihoodScale N)
    (B V₀ V₁ M H r Cθ : ℝ) (hBmax : B≤(N:ℝ)^3) (hM : 1≤M) (hr : 0<r) (hH : 0<H)
    (hCθ : 0≤Cθ) (hθ' : ∀ x,|deriv contactActivation x|≤Cθ)
    (v₀ : Pos) (hclass : SpeedClass N B V₀ V₁ v₀)
    (t : Fin n→ℝ) (y : Fin n→Pos) (ht : ∀ j,t j∈Icc 0 tf)
    (hTube : ContactTubes t y (H/B) (20*r) M V₀ V₁) :
    let a := H/B
    let s := contactBlockStart a t
    let θ := contactBlockTheta a t
    (∫ u in (0:ℝ)..tf,∑ i∈U,∑ j : Fin n,(Ico (s j) (t j)).indicator
      (fun u=>deriv (θ j) u*contactGateFactor B V₀ V₁ r t y j (u,γ u i)) u)≤
      (21168*M*logScale N^12)*(CR+2*Cs)*likelihoodScale N*(Cθ*tf/H) := by
  intro a s θ
  let G := 21168*M*logScale N^12
  let p := likelihoodScale N
  let F := contactGateFactor B V₀ V₁ r t y
  have hB : 0<B := zero_lt_one.trans_le (contact_speed_parameters N (by linarith) B V₀ V₁ v₀ hclass).1
  have ha : 0<a := div_pos hH hB
  have hθ : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (θ j) := fun j=>(contact_activation_scaled (t j) a ha).1
  have hwin := contact_block_windows a tf ha t ht
  let D := fun j i u=>deriv (θ j) u*F j (u,γ u i)
  have hD (j : Fin n) (i : Fin N) : ContinuousOn (D j i) (Icc 0 tf) := by
    have hVc := contact_velocity_cont ζ ε tf γ hS i
    have hXc := contact_position_cont ζ ε tf γ hS i
    exact ((hθ j).continuous_deriv (by simp)).continuousOn.mul
      ((contact_factor_smooth _ (contact_speed_scaled_smooth _ _ _) r (t j) (y j)).continuous.comp_continuousOn
        (continuousOn_id.prodMk (hXc.prodMk hVc)))
  have hInt := contact_gated_sum_integrable U s t D tf htf (fun j i _=>hD j i)
  let K := G*(CR+2*Cs)*p*(Cθ/H)
  have hK (u : ℝ) (hu : u∈Icc 0 tf) : (∑ i∈U,∑ j : Fin n,(Ico (s j) (t j)).indicator (D j i) u)≤K := by
    let J := contactRight s t u
    have hJ (j : Fin n) (hj : j∈J) : t j∈Icc u (u+a) := by
      obtain ⟨_,hs,ht'⟩ := Finset.mem_filter.mp hj
      exact ⟨ht'.le,by linarith [(hwin j).2.2.2]⟩
    have hm := contact_block_mass hN hL hn CR Cs hCR hCs U hU (γ u) (hFast u hu) B V₀ V₁ M a r hBmax hM hr v₀ hclass t y hTube u J hJ
    have he (i : Fin N) : (∑ j : Fin n,(Ico (s j) (t j)).indicator (D j i) u)=∑ j∈J,D j i u := by
      simp [J,contactRight,Finset.sum_filter,Set.indicator,mem_Ico]
    simp_rw [he]
    calc
      _ ≤ ∑ i∈U,∑ j∈J,(Cθ/a)*F j (u,γ u i) := by
        apply Finset.sum_le_sum; intro i hi; apply Finset.sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (contact_block_theta_deriv a ha t Cθ hθ' j u))
          (mul_nonneg (contact_speed_scaled_nonneg _ _ _ _) (cbBetaVec_pos _).le)
      _ = (Cθ/a)*(∑ i∈U,∑ j∈J,F j (u,γ u i)) := by simp_rw [Finset.mul_sum]
      _ = (Cθ/H)*(B*(∑ i∈U,∑ j∈J,F j (u,γ u i))) := by unfold a; field_simp
      _ ≤ K := (mul_le_mul_of_nonneg_left hm (div_nonneg hCθ hH.le)).trans_eq (by unfold K G p; ring)
  calc
    _ ≤ ∫ _u in (0:ℝ)..tf,K := intervalIntegral.integral_mono_on htf hInt (intervalIntegrable_const) hK
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [sub_zero,smul_eq_mul]; unfold K G p; ring

end ChaosF.Proofs
