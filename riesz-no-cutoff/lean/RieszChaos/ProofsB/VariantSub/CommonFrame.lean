module

public import RieszChaos.ProofsB.VariantSub.RestrictSmoothDatum

/-! # One clock and one rule for choosing all physical profile charts -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

structure VariantCommonFrame (A K : ℝ) (χ : ℝ → ℝ) where
  T : ℝ
  R : ℝ
  B : ℝ
  T_pos : 0<T
  T_le_one : T≤1
  R_nonneg : 0≤R
  B_nonneg : 0≤B
  short : T*R≤1
  stability_budget : (Real.exp (max 1 R*T)*T*K*(2*B+B*3^10)*(21:ℝ)^10) ≤ 1/2
  allFamilies : ∀ {a r : ℝ},1<a → a≤2 → 0≤r →
    ∀ {ell : ℕ} (s : Set (ParameterSpace ell)) (g : ParameterSpace ell → Phase → ℝ),
    (∀ p ∈ s,ContDiff ℝ 1 (g p)) →
    (∀ p ∈ s,∀ z,‖g p z‖ ≤ B*w1PhaseWeight z) →
    (∀ p ∈ s,∀ z,‖fderiv ℝ (g p) z‖ ≤ B*w1PhaseWeight z) →
    Nonempty (VariantPicardFamily ell T R a r χ s g)
  chart : ∀ {a r : ℝ},1<a → a≤2 → 0≤r →
    ∀ u : profileOA (A+1),VariantPhysicalProfile T R a r χ (normalizedExpDensity u)
  initial : ∀ u : profileOA (A+1),ContDiff ℝ ∞ (normalizedExpDensity u) ∧
    (∀ z,0<normalizedExpDensity u z) ∧
    (∀ z,‖normalizedExpDensity u z‖ ≤ B*w1PhaseWeight z ∧
      ‖fderiv ℝ (normalizedExpDensity u) z‖ ≤ B*w1PhaseWeight z ∧
      ‖fderiv ℝ (fun z=>Real.log (normalizedExpDensity u z)) z‖ ≤ B)
  smooth : ∀ (α ρ : ℕ→ℝ) (hα : ∀ N,2≤N→1<α N ∧ α N≤2) (hρ : ∀ N,2≤N→0≤ρ N)
    (u : profileOA (A+1)) (S : ∀ N : ℕ,ℝ→Config N→Config N),
    (∀ N,2≤N→IsVariantRieszParticleFlow (α N) (ρ N) χ (S N)) →
    IsSmoothVariantDatum T α ρ χ
      (normalizedExpDensity u,fun N=>if hN : 2≤N then
        (chart (hα N hN).1 (hα N hN).2 (hρ N hN) u).density
        else fun _=>normalizedExpDensity u,S)

set_option maxHeartbeats 1000000 in
theorem variant_common_frame {A K : ℝ} (Bmin : ℝ) (hA : 0≤A) (hK : 0≤K)
    {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ) :
    ∃ F : VariantCommonFrame A K χ, Bmin ≤ F.B := by
  obtain ⟨B₀,H,hB₀,hH,hInit₀⟩ := variant_smooth_initial_bounds hA
  let B := max B₀ Bmin
  have hB := hB₀.trans (le_max_left B₀ Bmin)
  have hInit (u : profileOA (A+1)) :
      let g := normalizedExpDensity u
      ContDiff ℝ ∞ g ∧ Integrable g ∧ (∀ z,0<g z) ∧ (∫ z,g z)=1 ∧
      (∀ z,‖g z‖ ≤ B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖ ≤ B*w1PhaseWeight z ∧
        ‖fderiv ℝ (fun z=>Real.log (g z)) z‖ ≤ B) ∧
      (∀ z w,‖fderiv ℝ (fun z=>Real.log (g z)) z-fderiv ℝ (fun z=>Real.log (g z)) w‖ ≤ H*‖z-w‖) ∧
      ∀ j k : ℕ,∃ V≥0,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ j g z‖ ≤ V := by
    obtain ⟨hg,hi,hp,hm,hb,hl,hr⟩ := hInit₀ u u.2
    exact ⟨hg,hi,hp,hm,fun z=>⟨
      (hb z).1.trans (mul_le_mul_of_nonneg_right (le_max_left B₀ Bmin) (w1_phase_weight_slow.1 z)),
      (hb z).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left B₀ Bmin) (w1_phase_weight_slow.1 z)),
      (hb z).2.2.trans (le_max_left B₀ Bmin)⟩,hl,hr⟩
  obtain ⟨T,R,hT,hT₁,hR,hTR,hSmall,hFam⟩ := variant_short_joint_family B K hB hK
  classical
  have hP {a r : ℝ} (ha : 1<a) (ha₂ : a≤2) (hr : 0≤r) (u : profileOA (A+1)) :
      Nonempty (VariantPhysicalProfile T R a r χ (normalizedExpDensity u)) := by
    let g := normalizedExpDensity u
    obtain ⟨hD,hi,hp,hm,hb,hl,hRapid⟩ := hInit u
    obtain ⟨P⟩ := hFam hχ ha ha₂ hr (ell:=0) univ (fun _=>g)
      (fun _ _=>hD.of_le (by simp)) (fun _ _ z=>(hb z).1) (fun _ _ z=>(hb z).2.1)
    obtain ⟨F,hF⟩ := variant_physical_profile_chart hT hT₁ hR hTR hB hχ ha ha₂ hr
      (hD.differentiable (by simp)) (fun z=>(hb z).1) (fun z=>(hb z).2.1) P
    exact ⟨F⟩
  let chart {a r : ℝ} (ha : 1<a) (ha₂ : a≤2) (hr : 0≤r) (u : profileOA (A+1)) :=
    Classical.choice (hP ha ha₂ hr u)
  refine ⟨⟨T,R,B,hT,hT₁,hR,hB,hTR,hSmall,fun ha ha₂ hr=>hFam hχ ha ha₂ hr,chart,?_,?_⟩,le_max_right _ _⟩
  · intro u
    obtain ⟨hD,_,hp,_,hb,_,_⟩ := hInit u
    exact ⟨hD,hp,hb⟩
  · intro α ρ hα hρ u S hS
    obtain ⟨hD,hi,hp,hm,hb,hl,hRapid⟩ := hInit u
    exact variant_smooth_datum_from_charts hT hT₁ hR hTR hB hH hχ hα hρ hD hi hp hm hb hl hRapid
      (fun N hN=>chart (hα N hN).1 (hα N hN).2 (hρ N hN) u) S hS

end RieszChaos.ProofsB
