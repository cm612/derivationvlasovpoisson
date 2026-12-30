module

public import RieszChaos.Setting.ParticleFlow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics

namespace RieszChaos.ProofsB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint continuity at `(s, γ s)` gives a uniform neighbourhood `η` in the two times. -/
lemma ect_joint_eta {A : ℝ → E → ℝ} {I : Set ℝ} {γ : ℝ → E} {s : ℝ} {e0 : E}
    (hAc : ContinuousWithinAt (fun q : ℝ × E => A q.1 q.2) (I ×ˢ univ) (s, e0))
    (hγc : ContinuousWithinAt γ I s) (hγ0 : γ s = e0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u ∈ I, ∀ r ∈ I, |u - s| < η → (|r - s|) < η → ‖A u (γ r) - A s e0‖ < ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hAc ε hε
  obtain ⟨δ2, hδ2, hγb⟩ := Metric.continuousWithinAt_iff.1 hγc (δ / 2) (by positivity)
  refine ⟨min δ δ2, lt_min hδ hδ2, fun u hu r hr hu' hr' => ?_⟩
  have h1 : dist u s < δ := by
    rw [Real.dist_eq]; exact lt_of_lt_of_le hu' (min_le_left _ _)
  have h2 : dist (γ r) (γ s) < δ := by
    have := hγb hr (by rw [Real.dist_eq]; exact lt_of_lt_of_le hr' (min_le_right _ _))
    linarith
  subst hγ0
  have hx : ((u, γ r) : ℝ × E) ∈ I ×ˢ univ := ⟨hu, mem_univ _⟩
  have hd : dist ((u, γ r) : ℝ × E) (s, γ s) < δ := by
    rw [Prod.dist_eq]
    exact max_lt h1 h2
  have := hball hx hd
  rw [dist_eq_norm] at this
  exact this

/-- **Chain rule along a path for a parametrised scalar function.**
`P u e` has partial `u`-derivative `A u e` (jointly continuous at `(s, γ s)`) and
`e`-derivative `B` at `γ s`; the path `γ` has derivative `v` at `s`.  Then
`u ↦ P u (γ u)` has derivative `A s (γ s) + B v` at `s` (within `I`). -/
theorem ect_chain_hasDerivWithinAt {P : ℝ → E → ℝ} {A : ℝ → E → ℝ} {I : Set ℝ}
    {γ : ℝ → E} {v : E} {s : ℝ} {B : E →L[ℝ] ℝ} (hI : Convex ℝ I) (hs : s ∈ I)
    (hPd : ∀ e : E, ∀ u ∈ I, HasDerivWithinAt (fun u => P u e) (A u e) I u)
    (hAc : ContinuousWithinAt (fun q : ℝ × E => A q.1 q.2) (I ×ˢ univ) (s, γ s))
    (hPf : HasFDerivAt (P s) B (γ s))
    (hγ : HasDerivWithinAt γ v I s) :
    HasDerivWithinAt (fun r => P r (γ r)) (A s (γ s) + B v) I s := by
  have hγc : ContinuousWithinAt γ I s := hγ.continuousWithinAt
  have hγlim : Tendsto γ (𝓝[I] s) (𝓝 (γ s)) := hγc
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hκpos : 0 < ‖v‖ + 1 := by positivity
  have hβpos : 0 < ‖B‖ + 1 := by positivity
  have hD2 := (hPf.isLittleO.comp_tendsto hγlim).bound
    (show 0 < c / (4 * (‖v‖ + 1)) by positivity)
  have hγ1 := (hasDerivWithinAt_iff_isLittleO.1 hγ).bound
    (show 0 < c / (4 * (‖B‖ + 1)) by positivity)
  have hγ2 := (hasDerivWithinAt_iff_isLittleO.1 hγ).bound one_pos
  obtain ⟨η, hη, hAη⟩ := ect_joint_eta hAc hγc rfl (show 0 < c / 8 by positivity)
  have hball : ∀ᶠ r in 𝓝[I] s, dist r s < η / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds s (by positivity))
  have hself : ∀ᶠ r in 𝓝[I] s, r ∈ I := self_mem_nhdsWithin
  filter_upwards [hD2, hγ1, hγ2, hball, hself] with r hD2r hγ1r hγ2r hbr hrI
  have hrs : (|r - s|) < η / 2 := by simpa [Real.dist_eq] using hbr
  have hrs' : (|r - s|) < η := by linarith
  set K : Set ℝ := I ∩ Icc (s - η / 2) (s + η / 2) with hKdef
  have hK : Convex ℝ K := hI.inter (convex_Icc _ _)
  have hsK : s ∈ K := ⟨hs, by constructor <;> linarith⟩
  have hrK : r ∈ K := ⟨hrI, by constructor <;> linarith [abs_lt.1 hrs]⟩
  have hbound : ∀ u ∈ K, ‖A u (γ r) - A s (γ r)‖ ≤ c / 4 := by
    intro u hu
    have hu' : |u - s| < η := by
      have := hu.2
      have h3 : |u - s| ≤ η / 2 := abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
      linarith
    have h1 := hAη u hu.1 r hrI hu' hrs'
    have h2 := hAη s hs r hrI (by simpa using hη) hrs'
    calc ‖A u (γ r) - A s (γ r)‖
        = ‖(A u (γ r) - A s (γ s)) - (A s (γ r) - A s (γ s))‖ := by congr 1; ring
      _ ≤ ‖A u (γ r) - A s (γ s)‖ + ‖A s (γ r) - A s (γ s)‖ := norm_sub_le _ _
      _ ≤ c / 4 := by linarith
  have hf : ∀ u ∈ K, HasDerivWithinAt
      (fun u => P u (γ r) - (u - s) * A s (γ r)) (A u (γ r) - A s (γ r)) K u := by
    intro u hu
    have h1 := HasDerivWithinAt.mono (hPd (γ r) u hu.1) (show K ⊆ I from fun x hx => hx.1)
    have h2 : HasDerivWithinAt (fun u : ℝ => (u - s) * A s (γ r)) (A s (γ r)) K u := by
      have := ((hasDerivWithinAt_id u K).sub_const s).mul_const (A s (γ r))
      simpa using this
    exact h1.sub h2
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbound hK hsK hrK
  simp only [sub_self, zero_mul, sub_zero] at hMVT
  -- the four error pieces
  have hD1 : ‖P r (γ r) - (r - s) * A s (γ r) - P s (γ r)‖ ≤ c / 4 * |r - s| :=
    hMVT.trans (le_of_eq (by rw [Real.norm_eq_abs]))
  have hD2' : ‖P s (γ r) - P s (γ s) - B (γ r - γ s)‖ ≤ c / 4 * (|r - s|) := by
    have hγκ : ‖γ r - γ s‖ ≤ (‖v‖ + 1) * (|r - s|) := by
      have h1 : ‖(r - s) • v‖ = (|r - s|) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have h2 : ‖γ r - γ s‖ ≤ ‖γ r - γ s - (r - s) • v‖ + ‖(r - s) • v‖ := by
        calc ‖γ r - γ s‖ = ‖(γ r - γ s - (r - s) • v) + (r - s) • v‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h3 : ‖γ r - γ s - (r - s) • v‖ ≤ (|r - s|) := by
        have := hγ2r
        simpa [Real.norm_eq_abs] using this
      nlinarith [abs_nonneg (r - s), norm_nonneg v]
    have hmul : c / (4 * (‖v‖ + 1)) * ‖γ r - γ s‖ ≤ c / 4 * (|r - s|) := by
      calc c / (4 * (‖v‖ + 1)) * ‖γ r - γ s‖
          ≤ c / (4 * (‖v‖ + 1)) * ((‖v‖ + 1) * (|r - s|)) :=
            mul_le_mul_of_nonneg_left hγκ (by positivity)
        _ = c / 4 * (|r - s|) := by field_simp
    have := hD2r
    exact le_trans this hmul
  have hD3 : ‖(r - s) * (A s (γ r) - A s (γ s))‖ ≤ c / 8 * (|r - s|) := by
    have h2 := hAη s hs r hrI (by simpa using hη) hrs'
    rw [norm_mul, Real.norm_eq_abs, mul_comm (c / 8)]
    exact mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg _)
  have hD4 : ‖B (γ r - γ s - (r - s) • v)‖ ≤ c / 4 * (|r - s|) := by
    have hBn : ‖B‖ ≤ ‖B‖ + 1 := by linarith
    have hx := hγ1r
    simp only [Real.norm_eq_abs] at hx
    calc ‖B (γ r - γ s - (r - s) • v)‖ ≤ ‖B‖ * ‖γ r - γ s - (r - s) • v‖ := B.le_opNorm _
      _ ≤ (‖B‖ + 1) * (c / (4 * (‖B‖ + 1)) * (|r - s|)) :=
          mul_le_mul hBn (by simpa [Real.norm_eq_abs] using hx) (norm_nonneg _) (by positivity)
      _ = c / 4 * (|r - s|) := by field_simp
  have hsplit : P r (γ r) - P s (γ s) - (r - s) • (A s (γ s) + B v) =
      (P r (γ r) - (r - s) * A s (γ r) - P s (γ r)) +
        (P s (γ r) - P s (γ s) - B (γ r - γ s)) +
        (r - s) * (A s (γ r) - A s (γ s)) +
        B (γ r - γ s - (r - s) • v) := by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  rw [hsplit]
  have t3 : ‖(P r (γ r) - (r - s) * A s (γ r) - P s (γ r)) + (P s (γ r) - P s (γ s) - B (γ r - γ s)) + (r - s) * (A s (γ r) - A s (γ s))‖ ≤ ‖(P r (γ r) - (r - s) * A s (γ r) - P s (γ r)) + (P s (γ r) - P s (γ s) - B (γ r - γ s))‖ + ‖(r - s) * (A s (γ r) - A s (γ s))‖ := norm_add_le _ _
  have t2 : ‖(P r (γ r) - (r - s) * A s (γ r) - P s (γ r)) + (P s (γ r) - P s (γ s) - B (γ r - γ s))‖ ≤ ‖P r (γ r) - (r - s) * A s (γ r) - P s (γ r)‖ + ‖P s (γ r) - P s (γ s) - B (γ r - γ s)‖ := norm_add_le _ _
  have t1 : ‖(P r (γ r) - (r - s) * A s (γ r) - P s (γ r)) + (P s (γ r) - P s (γ s) - B (γ r - γ s)) + (r - s) * (A s (γ r) - A s (γ s)) + B (γ r - γ s - (r - s) • v)‖ ≤ ‖(P r (γ r) - (r - s) * A s (γ r) - P s (γ r)) + (P s (γ r) - P s (γ s) - B (γ r - γ s)) + (r - s) * (A s (γ r) - A s (γ s))‖ + ‖B (γ r - γ s - (r - s) • v)‖ := norm_add_le _ _
  have hc8 : c / 8 * (|r - s|) ≤ c / 4 * (|r - s|) := by
    have := abs_nonneg (r - s)
    nlinarith
  have hfin : c / 4 * (|r - s|) + c / 4 * (|r - s|) + c / 8 * (|r - s|) + c / 4 * (|r - s|) ≤ c * ‖r - s‖ := by
    rw [Real.norm_eq_abs]
    have := abs_nonneg (r - s)
    nlinarith
  linarith

end RieszChaos.ProofsB
