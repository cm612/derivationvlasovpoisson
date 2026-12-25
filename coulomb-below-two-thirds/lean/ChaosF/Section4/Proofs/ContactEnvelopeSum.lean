module
public import ChaosF.Section4.Proofs.ContactSpeedEnvelope
public import ChaosF.Section4.Proofs.ContactTubeSum

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

/-- At a sufficiently large logarithmic scale the velocity tail absorbs
any polynomial number (here at most N¹⁰) of contact marks. -/
theorem contact_log_tail (N : ℕ) (hN : 1≤N) (hL : 40≤logScale N) :
    (N:ℝ)^10 * Real.exp (-(logScale N^2/4)) ≤ 1 := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : Real.exp (10*logScale N)=(2*(N:ℝ))^10 := by
    change Real.exp ((10:ℕ)*(logScale N)) = _
    rw [Real.exp_nat_mul]
    unfold logScale RepulsiveChaos.logScale
    rw [Real.exp_log (by positivity)]
  have hneg : -(logScale N^2/4)≤-(10*logScale N) := by
    nlinarith [mul_nonneg (show 0≤logScale N-40 by linarith) (show 0≤logScale N by linarith)]
  calc
    _ ≤ (N:ℝ)^10*Real.exp (-(10*logScale N)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by positivity)
    _ ≤ (2*(N:ℝ))^10*Real.exp (-(10*logScale N)) := by
      gcongr
      linarith
    _ = _ := by rw [Real.exp_neg,he]; field_simp

theorem contactEnvelope_bound (N : ℕ) (hL : 1≤logScale N) (B V₀ V₁ : ℝ) (v₀ v : Pos)
    (h : SpeedClass N B V₀ V₁ v₀) :
    contactEnvelope B V₀ V₁ v ≤ 756*logScale N^6 := by
  obtain ⟨hB,hup,_,_,_⟩ := contact_speed_parameters N hL B V₀ V₁ v₀ h
  have hL2 : 1≤logScale N^2 := by nlinarith
  let C := contact_speed_centres (2*V₀/B) (V₁/(2*B))
  have hcard : (C.card:ℝ)≤729*logScale N^6 := by
    unfold C
    refine (contact_speed_centres_card _ _ (by rw [hup]; linarith)).trans ?_
    rw [hup]
    calc
      _ ≤ (9*logScale N^2)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  unfold contactEnvelope contact_speed_scaled
  calc
    _ ≤ (2*logScale N^2+1)^3+(C.card:ℝ)*Real.exp (-logScale N^2) :=
      contact_speed_gamma_bound _ _ _ _ (by positivity)
    _ ≤ (3*logScale N^2)^3+(729*logScale N^6)*1 := by
      exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (mul_le_mul hcard (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) (Real.exp_pos _).le (by positivity))
    _ = _ := by ring

/-- The full positive contact test is O(M L¹²) on the velocity class and
on its complement. A weight between zero and one is allowed, provided
its support is confined to the flight window. -/
theorem contact_envelope_sum {n N : ℕ} (hN : 1≤N) (hL : 40≤logScale N)
    (hn : (n:ℝ)≤(N:ℝ)^10)
    (B V₀ V₁ a r M : ℝ) (hr : 0<r) (hM : 1≤M) (v₀ : Pos)
    (hclass : SpeedClass N B V₀ V₁ v₀)
    (t : Fin n→ℝ) (y : Fin n→Pos) (hT : ContactTubes t y a (20*r) M V₀ V₁)
    (u : ℝ) (x v : Pos) (S : Finset (Fin n)) (ω : Fin n→ℝ)
    (hω : ∀ j∈S,0≤ω j ∧ ω j≤1)
    (hwin : ∀ j∈S,ω j≠0 → t j∈Icc u (u+a)) :
    contactEnvelope B V₀ V₁ v * (∑ j∈S,ω j*cbBetaVec (r⁻¹ • (x+(t j-u)•v-y j))) ≤
      21168*M*logScale N^12 := by
  classical
  let G := contactEnvelope B V₀ V₁ v
  let L := logScale N
  let S' := S.filter (fun j=>ω j≠0)
  have hB := (contact_speed_parameters N (by linarith) B V₀ V₁ v₀ hclass).1
  have hG : 0≤G := contact_speed_scaled_nonneg _ _ _ _
  have hL1 : 1≤L := by unfold L; linarith
  have hsum : (∑ j∈S,ω j*cbBetaVec (r⁻¹ • (x+(t j-u)•v-y j))) ≤
      ∑ j∈S',cbBetaVec (r⁻¹ • (x+(t j-u)•v-y j)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : ω j=0
    · simp [h]
    · simp [h]
      exact mul_le_of_le_one_left (cbBetaVec_pos _).le (hω j hj).2
  by_cases hV : V₀≤‖v‖ ∧ ‖v‖≤V₁
  · have hb := contact_tube_sum_bound t y a r M V₀ V₁ hr (by linarith) hT u x v hV.1 hV.2 S'
      (fun j hj=>hwin j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2) (L^2) (by nlinarith)
    have htail : (n:ℝ)*Real.exp (-20*L^2)≤1 :=
      ((mul_le_mul hn (Real.exp_le_exp.mpr (by nlinarith : -20*L^2≤-(L^2/4))) (Real.exp_pos _).le (by positivity))).trans
        (contact_log_tail N hN hL)
    have hs' : ∑ j∈S',cbBetaVec (r⁻¹ • (x+(t j-u)•v-y j)) ≤ 28*M*L^6 := by
      refine hb.trans ?_
      have hp : 1≤L^6 := one_le_pow₀ hL1
      have hm : 1≤M*L^6 := one_le_mul_of_one_le_of_one_le hM hp
      have he : (L^2)^3 = L^6 := by ring
      rw [he]
      linarith
    exact (mul_le_mul_of_nonneg_left hsum hG).trans
      ((mul_le_mul (contactEnvelope_bound N hL1 B V₀ V₁ v₀ v hclass) hs'
        (Finset.sum_nonneg fun _ _=>(cbBetaVec_pos _).le) (by positivity)).trans_eq (by ring))
  · have htail := contactEnvelope_tail N (by linarith) B V₀ V₁ v₀ v hclass (by by_cases h : V₀≤‖v‖; exact Or.inr (lt_of_not_ge (fun h' => hV ⟨h,h'⟩)); exact Or.inl (lt_of_not_ge h))
    have hs' : (∑ j∈S,ω j*cbBetaVec (r⁻¹ • (x+(t j-u)•v-y j))) ≤ n := by
      calc
        _ ≤ ∑ _j∈S,(1:ℝ) := Finset.sum_le_sum fun j hj=>
          (mul_le_of_le_one_left (cbBetaVec_pos _).le (hω j hj).2).trans (cbBetaVec_le_one _)
        _ = (S.card:ℝ) := by simp
        _ ≤ _ := by exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin n))
    have hs0 : 0≤∑ j∈S,ω j*cbBetaVec (r⁻¹ • (x+(t j-u)•v-y j)) :=
      Finset.sum_nonneg fun j hj=>mul_nonneg (hω j hj).1 (cbBetaVec_pos _).le
    have hnexp : (n:ℝ)*Real.exp (-(L^2/4))≤1 :=
      (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans (contact_log_tail N hN hL)
    calc
      _ ≤ (729*L^6*Real.exp (-(L^2/4)))*(n:ℝ) := mul_le_mul htail hs' hs0 (by positivity)
      _ = 729*L^6*((n:ℝ)*Real.exp (-(L^2/4))) := by ring
      _ ≤ 729*L^6 := mul_le_of_le_one_right (by positivity) hnexp
      _ ≤ _ := by
        have hp : 1≤L^6 := one_le_pow₀ hL1
        have hm : 1≤M*L^6 := one_le_mul_of_one_le_of_one_le hM hp
        have h' := mul_le_mul_of_nonneg_right hm (by positivity : 0≤729*L^6)
        linarith [show 0≤M*L^12 by positivity]

end ChaosF.Proofs
