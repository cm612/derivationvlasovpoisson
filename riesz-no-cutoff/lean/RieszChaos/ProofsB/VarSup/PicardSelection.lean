module

public import RieszChaos.ProofsB.VarSup.PicardUniform
public import RieszChaos.ProofsB.VarSup.PicardStability
public import RieszChaos.ProofsB.VarSup.PicardWide
public import RieszChaos.ProofsB.VarSup.EncounterWindow

/-! # A common choice of profiles for every resampling description -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Function


namespace VarSupPicard

/-- Data for a single mesh frequency and time horizon, before the sample
size is chosen. The comparison property applies to any second description
of a solution with the same bounds. -/
structure Selection (α D : ℝ) where
  d : VarSupDirections
  τ : ℝ
  R : ℝ
  K : ℝ
  U : ℝ
  A : ℝ
  c : ℝ
  J : ℝ
  T : ℝ
  W : ℕ → ℕ → ℝ
  j₀ : ℕ
  hR : 0 ≤ R
  hK : 0 ≤ K
  hA : 0 ≤ A
  hc : 0 < c
  hJ : 1 ≤ J
  hT : T ∈ Ioc 0 (τ/d.L)
  hW : ∀ j k, 0 ≤ W j k
  small : U*(1+τ*d.L) ≤ d.L * (d.θ/4)
  f : VarSupParams → ℝ → Phase → ℝ
  φ : VarSupParams → ℝ → ℝ → Phase → Phase
  initial : ∀ p, f p 0 = varSupDatum d.L (varSupSeries p)
  off : ∀ p, ¬ VarSupWide D p → ∀ t, 0 < t → f p t = 0
  est : ∀ p, VarSupWide D p → Estimates α τ d.L R K U A c 6 W
    (varSupDatum d.L (varSupSeries p)) (f p) (φ p)
  compare : ∀ p, VarSupWide D p → ∀ g₀ g ψ, Estimates α τ d.L R K U A c 6 W g₀ g ψ →
    ∀ P : ℝ, 0 ≤ P → (∀ z, |Real.log (varSupDatum d.L (varSupSeries p) z) -
      Real.log (g₀ z)| ≤ P) → ∀ t ∈ Icc 0 T, ∀ z, |Real.log (f p t z) - Real.log (g t z)| ≤ 2*P
  block : ∀ j ≥ j₀, ∀ p, VarSupWide D p →
    ∃ (g : ParameterSpace (varSupEll j) → ℝ → Phase → ℝ)
      (ψ : ParameterSpace (varSupEll j) → ℝ → ℝ → Phase → Phase),
      (∀ η ∈ doubledParameterBox (2*varSupAmplitude D j) _,
        Estimates α τ d.L R K U A c 6 W (varSupDatum d.L (varSupSeries (update p j η)))
          (g η) (ψ η)) ∧
      ∀ t ∈ Icc 0 T, VarSupLogJets (fun η => g η t) (2*varSupAmplitude D j)
        (J*((2^j:ℕ):ℝ)^9)

theorem mem_wide_layer {D : ℝ} {p : VarSupParams} (hp : VarSupWide D p) (j : ℕ) :
    p j ∈ doubledParameterBox (2*varSupAmplitude D j) _ := by
  intro i
  have h := hp j i
  change |(4:ℝ)⁻¹ * p j i| ≤ varSupAmplitude D j at h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4⁻¹)] at h
  linarith

set_option maxHeartbeats 300000 in
theorem uncut_select {α : ℝ} (hα : 2 < α ∧ α < 3) (D : ℝ) :
    Nonempty (Selection α D) := by
  classical
  obtain ⟨C,hC,hi⟩ := varSup_wide_input D 6 le_rfl
  obtain ⟨j₀,hinput⟩ := eventually_atTop.1 hi
  obtain ⟨τ,R,K,U,A,c,hτ,hR,hK,hU,hUτ,hA,hc,hprofiles⟩ :=
    uncut_information_profiles hα 6 le_rfl C (1/800000000) (by norm_num)
  obtain ⟨d,hd,hθ⟩ := varSup_directions (800000000*U)
  have hL := zero_lt_one.trans_le d.hL
  have hosc : U*(1+τ*d.L) ≤ d.L * (d.θ/4) := by
    rw [hθ]
    nlinarith [mul_le_mul_of_nonneg_right hUτ hL.le]
  obtain ⟨J,hJ,W,hW,hprof⟩ := hprofiles d.L d.hL
  obtain ⟨σ,hσ,hstab⟩ := uncut_common_stability hα 6 C R K A hR hK hA hC
  let T := min (τ/d.L) (σ/d.L)
  have hT : T ∈ Ioc 0 (τ/d.L) :=
    ⟨lt_min (div_pos hτ hL) (div_pos hσ hL),min_le_left _ _⟩
  have hblock (j : ℕ) (hj : j₀ ≤ j) (p) (hp : VarSupWide D p) :=
    hprof _ _ _ _ _ (hinput j hj p hp)
  have hex (p : VarSupParams) :
      ∃ (g : ℝ → Phase → ℝ) (ψ : ℝ → ℝ → Phase → Phase),
        g 0 = varSupDatum d.L (varSupSeries p) ∧
        (¬ VarSupWide D p → ∀ t, 0 < t → g t = 0) ∧
        (VarSupWide D p → Estimates α τ d.L R K U A c 6 W
          (varSupDatum d.L (varSupSeries p)) g ψ) := by
    by_cases hp : VarSupWide D p
    · obtain ⟨g,ψ,hg,_⟩ := hblock j₀ le_rfl p hp
      have he := hg (p j₀) (mem_wide_layer hp j₀)
      rw [varSup_wide_datum d.L hp,update_eq_self] at he
      exact ⟨g (p j₀),ψ (p j₀),he.initial,fun hn => (hn hp).elim,fun _ => he⟩
    · exact ⟨fun t => if t = 0 then varSupDatum d.L (varSupSeries p) else 0,
        fun _ _ => id,by simp,fun _ _ ht => ite_eq_right ht.ne',
        fun h => (hp h).elim⟩
  choose f φ hinit hoff hest using hex
  refine ⟨⟨d,τ,R,K,U,A,c,J,T,W,j₀,hR,hK,hA,hc,hJ,hT,hW,hosc,
    f,φ,hinit,hoff,hest,?_,?_⟩⟩
  · intro p hp g₀ g ψ hg P hP hin
    have hf := hest p hp
    have hsub : Icc 0 T ⊆ Icc 0 (τ/d.L) := Icc_subset_Icc_right hT.2
    have he := varSup_wide_datum d.L hp j₀ (p j₀)
    rw [update_eq_self] at he
    refine hstab d.L d.hL T hT.1.le (min_le_right _ _) (f p) g (φ p) ψ _ _ _ _ _
      (hinput j₀ le_rfl p hp) (p j₀) (mem_wide_layer hp j₀) g₀ P hP hf.flow hg.flow hf.lip
      (fun t _ => ⟨(hf.smooth t).continuous,(hg.smooth t).continuous⟩)
      (fun t _ z => ⟨hf.pos t z,hg.pos t z⟩)
      (fun t ht z => ⟨hf.weight t (hsub ht) z,hg.weight t (hsub ht) z⟩)
      ?_ (fun t _ x => ⟨hf.field t x,hg.field t x⟩) ?_
    · rw [he]
      exact fun t ht z => ⟨hf.transport t (hsub ht) z,hg.transport t (hsub ht) z⟩
    · rw [he]
      exact hin
  · intro j hj p hp
    obtain ⟨g,ψ,hg,hjet⟩ := hblock j hj p hp
    refine ⟨g,ψ,?_,fun t ht => hjet t ⟨ht.1,ht.2.trans hT.2⟩⟩
    intro η hη
    rw [← varSup_wide_datum d.L hp]
    exact hg η hη

end VarSupPicard
end RieszChaos.ProofsB
