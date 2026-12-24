module
public import RepulsiveChaos.Likelihood.Outer.ExteriorCaps
public import RepulsiveChaos.Likelihood.Outer.ExteriorTransfer

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- The joint bad event uses only the three final middle quantities. The
intermediate near/repeated and distinct tests are used at deterministic time. -/
noncomputable def middleBad {N : ℕ} (δ σ γ : ℝ) (χ : ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) : Set (Config N) :=
  {Z | likelihoodScale δ N*avgTau δ N*(N:ℝ)^(-γ) <
      |pairSum Finset.univ (primitiveP f φ (middleForce χ δ σ N) N (avgTau δ N) t) Z| ∨
    likelihoodScale δ N*(N:ℝ)^(-γ) <
      |pairSum Finset.univ (primitiveB f φ (middleForce χ δ σ N) N (avgTau δ N) t) Z| ∨
    2*likelihoodScale δ N*(N:ℝ)^(-γ) < |tripleForceError χ δ σ f φ t Z|}

set_option maxHeartbeats 800000 in
/-- Deterministic-time middle bad event has exponential confidence after
combining A03, A06 and A07. -/
theorem outer_middle_fixed_test (δ σ T pad Cdata cdata a : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      averagingWindow T pad (avgTau δ N) t ∧
      productLaw f t N (middleBad δ σ γ χ f φ t) ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N)) := by
  let b := a+2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨γ₁,hγ₁,n₁,h1⟩ := primitive_product_test δ σ T pad Cdata cdata b χ hχ hδ hδ' hσ hσ' hb
  obtain ⟨γ₂,hγ₂,n₂,h2⟩ := middle_near_repeated_test_proof δ σ T pad Cdata cdata b χ hχ hδ hδ' hσ hσ' hb
  obtain ⟨γ₃,hγ₃,n₃,h3⟩ := middle_distinct_test_proof δ σ T pad Cdata cdata b χ hχ hδ hδ' hσ hσ' hb
  let γ := min 1 (min γ₁ (min γ₂ γ₃))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ,hγ,min_le_left _ _,max n₁ (max n₂ n₃),?_⟩
  intro f hf φ hφ N hN hN2 t ht
  obtain ⟨haw,G₁,hG₁,hg₁⟩ := h1 f hf φ hφ N (le_trans (le_max_left _ _) hN) hN2 t ht
  obtain ⟨G₂,hG₂,hg₂⟩ := h2 f hf φ hφ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hN2 t ht
  obtain ⟨G₃,hG₃,hg₃⟩ := h3 f hf φ hφ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) hN2 t ht
  let p := likelihoodScale δ N
  have hp1 : 1 ≤ p := (outer_a06_scales δ hδ hδ' hN2).1
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow₁ : (N:ℝ)^(-γ₁) ≤ (N:ℝ)^(-γ) := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    have : γ ≤ γ₁ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hpow₂ : (N:ℝ)^(-γ₂) ≤ (N:ℝ)^(-γ) := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    have : γ ≤ γ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hpow₃ : (N:ℝ)^(-γ₃) ≤ (N:ℝ)^(-γ) := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    have : γ ≤ γ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  refine ⟨haw,?_⟩
  have hsub : middleBad (N:=N) δ σ γ χ f φ t ⊆ G₁ᶜ ∪ G₂ᶜ ∪ G₃ᶜ := by
    intro Z hZ
    by_contra hh
    have hz₁ : Z ∈ G₁ := by by_contra h; exact hh (Or.inl (Or.inl h))
    have hz₂ : Z ∈ G₂ := by by_contra h; exact hh (Or.inl (Or.inr h))
    have hz₃ : Z ∈ G₃ := by by_contra h; exact hh (Or.inr h)
    have hPB := hg₁ Z hz₁ (middleForce χ δ σ N) (by simp)
    have hP := hPB.1.trans (mul_le_mul_of_nonneg_left hpow₁ (mul_nonneg hp.le haw.2.2.le))
    have hB := hPB.2.trans (mul_le_mul_of_nonneg_left hpow₁ hp.le)
    have hNrep := (hg₂ Z hz₂).trans (mul_le_mul_of_nonneg_left hpow₂ hp.le)
    have hdist := (hg₃ Z hz₃).trans (mul_le_mul_of_nonneg_left hpow₃ hp.le)
    have htr := outer_triple_split_bound (fun i j => middleGrad χ δ σ N f φ t (Z i) (Z j))
      (forceRow δ σ f t Z) (fun i k => ‖(Z i).1-(Z k).1‖) ((scatterS δ N)^2)
    have htr' : |tripleForceError χ δ σ f φ t Z| ≤ 2*p*(N:ℝ)^(-γ) := by
      unfold tripleForceError
      exact htr.trans ((add_le_add hNrep hdist).trans_eq (by ring))
    rcases hZ with h | h | h
    · exact (not_lt_of_ge hP) h
    · exact (not_lt_of_ge hB) h
    · exact (not_lt_of_ge htr') h
  have h₁ : productLaw f t N G₁ᶜ ≤ ENNReal.ofReal (Real.exp (-b*p)) := by simpa [p] using hG₁.2
  have h₂ : productLaw f t N G₂ᶜ ≤ ENNReal.ofReal (Real.exp (-b*p)) := by simpa [p] using hG₂.2
  have h₃ : productLaw f t N G₃ᶜ ≤ ENNReal.ofReal (Real.exp (-b*p)) := by simpa [p] using hG₃.2
  calc _ ≤ productLaw f t N (G₁ᶜ ∪ G₂ᶜ ∪ G₃ᶜ) := measure_mono hsub
    _ ≤ productLaw f t N G₁ᶜ+productLaw f t N G₂ᶜ+productLaw f t N G₃ᶜ :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (Real.exp (-b*p))+ENNReal.ofReal (Real.exp (-b*p))+ENNReal.ofReal (Real.exp (-b*p)) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = ENNReal.ofReal (3*Real.exp (-b*p)) := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
      congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have hexp : 3 ≤ Real.exp (2*p) := by linarith [Real.add_one_le_exp (2*p)]
      calc _ ≤ Real.exp (2*p)*Real.exp (-b*p) := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [b,p]; ring)

/-- Measurability of the clamped joint bad set follows directly from the
primitive and total triple regularity. -/
theorem outer_middleBad_measurable {N : ℕ} {δ σ T γ : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hP : Continuous (fun q : ℝ × Phase × Phase => primitiveP f φ
      (middleForce χ δ σ N) N (avgTau δ N) (tpClamp T q.1) q.2.1 q.2.2))
    (hB : Continuous (fun q : ℝ × Phase × Phase => primitiveB f φ
      (middleForce χ δ σ N) N (avgTau δ N) (tpClamp T q.1) q.2.1 q.2.2))
    (hD : Measurable (fun q : ℝ × Config N => tripleForceError χ δ σ f φ (tpClamp T q.1) q.2)) :
    MeasurableSet {q : ℝ × Config N | q.2 ∈ middleBad δ σ γ χ f φ (tpClamp T q.1)} := by
  have hmP := (outer_pairSum_joint (N:=N) (fun t => primitiveP f φ (middleForce χ δ σ N) N
    (avgTau δ N) (tpClamp T t)) hP).measurable
  have hmB := (outer_pairSum_joint (N:=N) (fun t => primitiveB f φ (middleForce χ δ σ N) N
    (avgTau δ N) (tpClamp T t)) hB).measurable
  exact (measurableSet_lt measurable_const hmP.abs).union
    ((measurableSet_lt measurable_const hmB.abs).union (measurableSet_lt measurable_const hD.abs))

end RepulsiveChaos
