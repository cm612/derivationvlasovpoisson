module
public import ChaosF.Section4.Proofs.ContactGammaGrid
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

/-- A normalized speed class uses the same interval [L²,2L²] in every
high shell and [0,2L²] in the low shell. -/
noncomputable def contactEnvelope (B V₀ V₁ : ℝ) : Pos→ℝ :=
  contact_speed_scaled (2*V₀/B) (V₁/(2*B)) B

theorem contact_speed_parameters (N : ℕ) (hL : 1≤logScale N) (B V₀ V₁ : ℝ) (v : Pos)
    (h : SpeedClass N B V₀ V₁ v) :
    1≤B ∧ V₁/(2*B)=2*logScale N^2 ∧
      (V₀=0 ∨ V₀/B=logScale N^2/2) ∧
      2*V₀≤‖v‖ ∧ ‖v‖≤V₁/2 := by
  rcases h with ⟨rfl,rfl,rfl,hv⟩ | ⟨V,hV,rfl,rfl,rfl,hv,hv'⟩
  · exact ⟨le_rfl,by ring,Or.inl rfl,by simp,hv.trans_eq (by ring)⟩
  · have hLpos : 0<logScale N^2 := by positivity
    have hVpos : 0<V := hLpos.trans_le hV
    refine ⟨(le_div_iff₀ hLpos).mpr (by simpa using hV),?_ ,Or.inr ?_,?_,?_⟩
    · field_simp <;> ring
    · field_simp <;> ring
    · linarith
    · linarith

theorem contactEnvelope_lower (N : ℕ) (hL : 1≤logScale N) (B V₀ V₁ : ℝ) (v : Pos)
    (h : SpeedClass N B V₀ V₁ v) :
    Real.exp (-6)≤contactEnvelope B V₀ V₁ v := by
  obtain ⟨hB,_,_,hlo,hhi⟩ := contact_speed_parameters N hL B V₀ V₁ v h
  have hB' : 0<B := zero_lt_one.trans_le hB
  unfold contactEnvelope contact_speed_scaled
  apply contact_speed_gamma_lower
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hB'.le),div_eq_mul_inv,mul_comm B⁻¹]
    exact mul_le_mul_of_nonneg_right hlo (inv_nonneg.mpr hB'.le)
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hB'.le)]
    have he : V₁/(2*B) = (V₁/2)*B⁻¹ := by field_simp
    rw [he,mul_comm B⁻¹]
    exact mul_le_mul_of_nonneg_right hhi (inv_nonneg.mpr hB'.le)

theorem contact_speed_centres_card (V₀ V₁ : ℝ) (hV : 1≤V₁) :
    ((contact_speed_centres V₀ V₁).card:ℝ) ≤ (2*V₁+5)^3 := by
  have h1 := (Finset.card_le_card (Finset.filter_subset _ _ :
      contact_speed_centres V₀ V₁ ⊆ vc_vgrid 1 (⌈V₁⌉₊+1))).trans (vc_vgrid_card 1 (⌈V₁⌉₊+1))
  have h2 : ((⌈V₁⌉₊:ℕ):ℝ) ≤ V₁+1 := (Nat.ceil_lt_add_one (by linarith : 0≤V₁)).le
  calc
    _ ≤ (2*((⌈V₁⌉₊:ℕ):ℝ)+3)^3 := by exact_mod_cast h1
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _

/-- The class envelope is exponentially small outside its larger
velocity shell. The normalization by B prevents any loss at high speeds. -/
theorem contactEnvelope_tail (N : ℕ) (hL : 2≤logScale N) (B V₀ V₁ : ℝ) (v₀ v : Pos)
    (h : SpeedClass N B V₀ V₁ v₀)
    (hout : ‖v‖<V₀ ∨ V₁<‖v‖) :
    contactEnvelope B V₀ V₁ v ≤
      729*logScale N^6*Real.exp (-(logScale N^2/4)) := by
  obtain ⟨hB,hup,hlo,_,_⟩ := contact_speed_parameters N (by linarith) B V₀ V₁ v₀ h
  have hB' : 0<B := zero_lt_one.trans_le hB
  have hL2 : 4≤logScale N^2 := by nlinarith
  let C := contact_speed_centres (2*V₀/B) (V₁/(2*B))
  have hcard : (C.card:ℝ)≤729*logScale N^6 := by
    unfold C
    refine (contact_speed_centres_card _ _ (by rw [hup]; linarith)).trans ?_
    rw [hup]
    calc
      _ ≤ (9*logScale N^2)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have htail (w : Pos) (hw : w∈C) : logScale N^2/4≤‖B⁻¹•v-w‖ := by
    have hw' := (Finset.mem_filter.mp hw).2
    rw [hup] at hw'
    have hnorm : ‖B⁻¹•v‖=‖v‖/B := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hB'.le),div_eq_mul_inv,mul_comm]
    have hx := norm_sub_norm_le (B⁻¹•v) w
    have hy := norm_sub_norm_le w (B⁻¹•v)
    rw [norm_sub_rev] at hy
    rw [hnorm] at hx hy
    rcases hout with hlt | hgt
    · have hlv := (div_lt_div_iff_of_pos_right hB').mpr hlt
      rcases hlo with hv0 | hl
      · rw [hv0] at hlt; exact (not_lt_of_ge (norm_nonneg _ ) hlt).elim
      · have hwl : logScale N^2-1≤‖w‖ := by
          have he : 2*V₀/B=logScale N^2 := by rw [mul_div_assoc,hl]; ring
          rw [he] at hw'; exact hw'.1
        rw [hl] at hlv
        linarith
    · have hgt' := (div_lt_div_iff_of_pos_right hB').mpr hgt
      have he : V₁/B = 4*logScale N^2 := by
        calc
          _ = 2*(V₁/(2*B)) := by field_simp
          _ = _ := by rw [hup]; ring
      rw [he] at hgt'
      linarith [hw'.2]
  unfold contactEnvelope contact_speed_scaled
  exact (contact_speed_gamma_tail _ _ _ _ htail).trans
    (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)

end ChaosF.Proofs
