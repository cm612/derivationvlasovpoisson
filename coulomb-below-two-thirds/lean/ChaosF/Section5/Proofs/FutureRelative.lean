module
public import ChaosF.Section5.Proofs.FutureJointMass

@[expose] public section
namespace ChaosF.Proofs
open Set ChaosF.S3

/-- A two-sided short-time drift estimate about an arbitrary issuing
lag. No bound on either absolute velocity is needed. -/
theorem future_relative_drift {E : Env} {pad Cf cf t₀ u s : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad)
    (hW : ∀ w∈uIcc u s,t₀+w∈paddedWindow E.T pad)
    (hsm : max 1 Cf*|s-u|≤1/21)
    (x y : Phase) (P Q : ℝ) (hP : 0≤P) (hQ : 0≤Q)
    (hx : ‖(ref E.φ t₀ u x).1-(ref E.φ t₀ u y).1‖≤P)
    (hv : ‖(ref E.φ t₀ u x).2-(ref E.φ t₀ u y).2‖≤Q) :
    ‖(ref E.φ t₀ s x).1-(ref E.φ t₀ s y).1‖≤P+2*max P Q*|s-u| ∧
    ‖(ref E.φ t₀ s x).2-(ref E.φ t₀ s y).2‖≤Q+2*max 1 Cf*max P Q*|s-u| := by
  have hK : 0≤max 1 Cf := zero_le_one.trans (le_max_left _ _)
  have hM : 0≤max P Q := hP.trans (le_max_left _ _)
  by_cases hus : u≤s
  · rw [abs_of_nonneg (sub_nonneg.mpr hus)] at hsm ⊢
    have hW' : ∀ w∈Icc u s,t₀+w∈paddedWindow E.T pad := by
      simpa only [uIcc_of_le hus] using hW
    obtain ⟨h₁,h₂⟩ := vp_compare_char E.T pad Cf cf E.f hE.data E.φ hE.flow t₀ ht₀ x y u s P Q hP hQ hus hsm hW' hx hv
    have hl : 0≤s-u := sub_nonneg.mpr hus
    exact ⟨h₁.trans (by nlinarith [mul_nonneg hM hl]),h₂.trans (by nlinarith [mul_nonneg (mul_nonneg hK hM) hl])⟩
  · have hsu : s≤u := le_of_not_ge hus
    rw [abs_of_nonpos (sub_nonpos.mpr hsu)] at hsm ⊢
    have hsm' : max 1 Cf*(u-s)≤1/21 := by convert hsm using 1; ring
    have hW' : ∀ w∈Icc s u,t₀+w∈paddedWindow E.T pad := by simpa only [uIcc_comm u s,uIcc_of_le hsu] using hW
    let a := fun w=>ref E.φ t₀ w x
    let b := fun w=>ref E.φ t₀ w y
    change ‖(a u).1-(b u).1‖≤P at hx
    change ‖(a u).2-(b u).2‖≤Q at hv
    let d := ‖a s-b s‖
    have hd : 0≤d := norm_nonneg _
    have hsδ : s+(u-s)=u := by ring
    have hda : ∀ w∈Icc s (s+(u-s)),HasDerivAt a ((a w).2,RepulsiveChaos.E E.f (t₀+w) (a w).1) w := by
      rw [hsδ]
      exact fun w hw=>sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ w ht₀ (hW' w hw) x
    have hdb : ∀ w∈Icc s (s+(u-s)),HasDerivAt b ((b w).2,RepulsiveChaos.E E.f (t₀+w) (b w).1) w := by
      rw [hsδ]
      exact fun w hw=>sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ w ht₀ (hW' w hw) y
    have hF : ∀ w∈Icc s (s+(u-s)),∀ x y : Pos,‖RepulsiveChaos.E E.f (t₀+w) x-RepulsiveChaos.E E.f (t₀+w) y‖≤Cf*‖x-y‖ := by
      rw [hsδ]
      exact fun w hw=>sp_E_lip E.T pad Cf cf E.f hE.data (t₀+w) (hW' w hw)
    have h := sp_drift Cf (u-s) d s a b (fun w=>RepulsiveChaos.E E.f (t₀+w))
      (sub_nonneg.mpr hsu) hda hdb hF le_rfl u (by rw [hsδ]; exact ⟨hsu,le_rfl⟩)
    have hexp := sp_exp_small (max 1 Cf*(u-s)) (mul_nonneg hK (sub_nonneg.mpr hsu)) hsm'
    have hM₁ : d*Real.exp (max 1 Cf*(u-s))*(u-s)≤d*(21/20)*(u-s) := by gcongr
    have hM₂ : max 1 Cf*(d*Real.exp (max 1 Cf*(u-s)))*(u-s)≤max 1 Cf*d*(21/20)*(u-s) := by
      calc
        _ = max 1 Cf*(d*Real.exp (max 1 Cf*(u-s))*(u-s)) := by ring
        _ ≤ max 1 Cf*(d*(21/20)*(u-s)) := mul_le_mul_of_nonneg_left hM₁ hK
        _ = _ := by ring
    have hδ : u-s≤1/21 := by nlinarith [mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) Cf) (sub_nonneg.mpr hsu)]
    have hX : ‖(a s).1-(b s).1‖≤P+d*(21/20)*(u-s) := by
      have hh := vp_norm_split ((a s).1-(b s).1) ((a u).1-(b u).1)
      rw [norm_sub_rev ((a s).1-(b s).1) ((a u).1-(b u).1)] at hh
      linarith [hx,h.1.trans hM₁]
    have hV : ‖(a s).2-(b s).2‖≤Q+max 1 Cf*d*(21/20)*(u-s) := by
      have hh := vp_norm_split ((a s).2-(b s).2) ((a u).2-(b u).2)
      rw [norm_sub_rev ((a s).2-(b s).2) ((a u).2-(b u).2)] at hh
      linarith [hv,h.2.trans hM₂]
    have hdM : d≤(20/19)*max P Q := by
      have hXd : d*(21/20)*(u-s)≤d/20 := by nlinarith [mul_le_mul_of_nonneg_left hδ hd]
      have hVd : max 1 Cf*d*(21/20)*(u-s)≤d/20 := by nlinarith [mul_le_mul_of_nonneg_left hsm' hd]
      have hh : d≤max P Q+d/20 := by
        calc
          d = max ‖(a s).1-(b s).1‖ ‖(a s).2-(b s).2‖ := by unfold d; rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
          _ ≤ _ := max_le (by linarith [hX,le_max_left P Q]) (by linarith [hV,le_max_right P Q])
      linarith
    have hd₁ : d*(21/20)*(u-s)≤2*max P Q*(u-s) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hsu)
      linarith
    have hd₂ : max 1 Cf*d*(21/20)*(u-s)≤2*max 1 Cf*max P Q*(u-s) := by
      have hh := mul_le_mul_of_nonneg_left hd₁ hK
      convert hh using 1 <;> ring
    exact ⟨hX.trans (by linarith),hV.trans (by linarith)⟩
end ChaosF.Proofs
