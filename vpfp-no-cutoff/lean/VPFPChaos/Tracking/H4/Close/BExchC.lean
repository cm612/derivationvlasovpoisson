module

public import VPFPChaos.Tracking.H4.Close.BExchB

/-!
# Lintegral transport and the single and pair exchanges for the H4 weights

For a relabelling `σ` fixing the labels `< k` and preserving the labels `≥ k`, the lintegral of
`weight_k(ω) · H(Z_{1..k}, Z)` equals the lintegral with `Z` replaced by its relabelling
`Z ∘ σ`. The single exchange swaps one label `≥ k` with another, and the pair exchange maps two
distinct labels `≥ k` to the labels `k` and `k+1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3 VPFPChaos.Tracking.H4
open scoped NNReal ENNReal

/-- Transport of the weighted lintegral along a relabelling of the sample. -/
theorem trkH4b_transport (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n k : ℕ} (hk : k ≤ n) (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) {ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure (initialMeasure fIn)]
    (hN : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T) (hW : IsWienerMeasure W)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T) (σ : Equiv.Perm (Fin n))
    (hσk : ∀ j : Fin n, k ≤ (j : ℕ) ↔ k ≤ ((σ j : Fin n) : ℕ))
    (hσlab : ∀ i : Fin n, (i : ℕ) < k → σ i = i) (H : (Fin k → Phase) → (Fin n → Phase) → ℝ≥0∞) :
    ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        * H (fun i : Fin k => Z ω s (Fin.castLE hk i)) (fun j => Z ω s j) ∂(sampleLaw n fIn W)
      = ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        * H (fun i : Fin k => Z ω s (Fin.castLE hk i)) (fun j => Z ω s (σ j))
          ∂(sampleLaw n fIn W) := by
  let F : Config n × Noise n → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
      * H (fun i : Fin k => Z ω s (Fin.castLE hk i)) (fun j => Z ω s j)
  have hmp := trkH4b_measurePreserving (n := n) (fIn := fIn) hW σ
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
  have step1 : ∫⁻ ω, F ω ∂(sampleLaw n fIn W)
      = ∫⁻ ω, F (trkX3_permSampleEquiv σ ω) ∂(sampleLaw n fIn W) :=
    (hmp.lintegral_comp_emb (trkX3_permSampleEquiv σ).measurableEmbedding F).symm
  have step2 : ∫⁻ ω, F (trkX3_permSampleEquiv σ ω) ∂(sampleLaw n fIn W)
      = ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        * H (fun i : Fin k => Z ω s (Fin.castLE hk i)) (fun j => Z ω s (σ j))
          ∂(sampleLaw n fIn W) := by
    apply lintegral_congr_ae
    filter_upwards [hZ, trkH4b_perm_ae hN hn hν hT hW hZ σ] with ω _ h2
    have hw := trkH4b_weight_perm φ m N b M0 T E hk α u Gfun mfun hs htT hT σ hσk
      (ω := ω) (fun r hr => h2 r hr)
    have hZs : Z (trkX3_permSample σ ω) s = fun j => Z ω s (σ j) :=
      funext fun j => congrFun (h2 s hsT) j
    have hzk : (fun i : Fin k => Z (trkX3_permSample σ ω) s (Fin.castLE hk i))
        = fun i : Fin k => Z ω s (Fin.castLE hk i) := by
      funext i
      have hlt : ((Fin.castLE hk i : Fin n) : ℕ) < k := by
        rw [Fin.val_castLE]
        exact i.isLt
      rw [congrFun (h2 s hsT) (Fin.castLE hk i)]
      show Z ω s (σ (Fin.castLE hk i)) = Z ω s (Fin.castLE hk i)
      rw [hσlab _ hlt]
    simp only [F, trkX3_permSampleEquiv_apply]
    rw [hw, hzk, hZs]
  exact step1.trans step2

/-- Single exchange: two labels `i, j ≥ k` give the same weighted lintegral. -/
theorem trkH4b_exch_single (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n k : ℕ} (hk : k ≤ n) (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) {ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure (initialMeasure fIn)]
    (hN : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T) (hW : IsWienerMeasure W)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T)
    (G : (Fin k → Phase) → Phase → ℝ≥0∞) {i j : Fin n} (hi : k ≤ (i : ℕ)) (hj : k ≤ (j : ℕ)) :
    ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        * G (fun a : Fin k => Z ω s (Fin.castLE hk a)) (Z ω s i) ∂(sampleLaw n fIn W)
      = ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        * G (fun a : Fin k => Z ω s (Fin.castLE hk a)) (Z ω s j) ∂(sampleLaw n fIn W) := by
  have hσlab : ∀ x : Fin n, (x : ℕ) < k → Equiv.swap i j x = x := by
    intro x hx
    have hxi : x ≠ i := by
      intro h
      rw [h] at hx
      omega
    have hxj : x ≠ j := by
      intro h
      rw [h] at hx
      omega
    exact Equiv.swap_apply_of_ne_of_ne hxi hxj
  have := trkH4b_transport φ m N b M0 T E hk α u Gfun mfun hN hn hν hT hW hZ hs htT
    (Equiv.swap i j) (trkH4b_swap_pres hi hj) hσlab (fun z y => G z (y i))
  simpa [Equiv.swap_apply_left] using this

/-- Pair exchange: two distinct labels `i₁, i₂ ≥ k` give the lintegral at labels `k, k+1`. -/
theorem trkH4b_exch_pair (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n k : ℕ} (hk : k ≤ n) (hb : k + 1 < n) (α : ℝ) (u : ℝ → Phase → ℝ)
    (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ) {ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure (initialMeasure fIn)]
    (hN : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T) (hW : IsWienerMeasure W)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T)
    (G : (Fin k → Phase) → Phase → Phase → ℝ≥0∞) {i1 i2 : Fin n}
    (hi1 : k ≤ (i1 : ℕ)) (hi2 : k ≤ (i2 : ℕ)) (hne : i1 ≠ i2) :
    ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        * G (fun a : Fin k => Z ω s (Fin.castLE hk a)) (Z ω s i1) (Z ω s i2)
          ∂(sampleLaw n fIn W)
      = ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        * G (fun a : Fin k => Z ω s (Fin.castLE hk a)) (Z ω s ⟨k, by omega⟩)
          (Z ω s ⟨k + 1, hb⟩) ∂(sampleLaw n fIn W) := by
  have ha : k < n := by omega
  let σ1 : Equiv.Perm (Fin n) := Equiv.swap i1 ⟨k, ha⟩
  let p : Fin n := σ1 i2
  let σ2 : Equiv.Perm (Fin n) := Equiv.swap p ⟨k + 1, hb⟩
  let σ : Equiv.Perm (Fin n) := σ1.trans σ2
  have hA : k ≤ ((⟨k, ha⟩ : Fin n) : ℕ) := le_rfl
  have hB : k ≤ ((⟨k + 1, hb⟩ : Fin n) : ℕ) := Nat.le_succ k
  have h1 : ∀ l : Fin n, k ≤ (l : ℕ) ↔ k ≤ ((σ1 l : Fin n) : ℕ) :=
    trkH4b_swap_pres hi1 hA
  have hp : k ≤ (p : ℕ) := (h1 i2).mp hi2
  have h2 : ∀ l : Fin n, k ≤ (l : ℕ) ↔ k ≤ ((σ2 l : Fin n) : ℕ) :=
    trkH4b_swap_pres hp hB
  have hσk : ∀ j : Fin n, k ≤ (j : ℕ) ↔ k ≤ ((σ j : Fin n) : ℕ) :=
    fun l => (h1 l).trans (h2 (σ1 l))
  have hσlab : ∀ x : Fin n, (x : ℕ) < k → σ x = x := by
    intro x hx
    have hx1 : σ1 x = x := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        rw [h] at hx
        omega
      · intro h
        rw [h] at hx
        exact absurd hx (lt_irrefl k)
    have hx2 : σ2 x = x := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        rw [h] at hx
        omega
      · intro h
        rw [h] at hx
        exact absurd hx (not_lt.mpr (Nat.le_succ k))
    show σ2 (σ1 x) = x
    rw [hx1, hx2]
  have hne' : (⟨k, ha⟩ : Fin n) ≠ p := by
    intro h
    apply hne
    apply (Equiv.swap i1 ⟨k, ha⟩).injective
    rw [Equiv.swap_apply_left]
    exact h
  have hne'' : (⟨k, ha⟩ : Fin n) ≠ ⟨k + 1, hb⟩ := by
    intro h
    exact absurd (Fin.mk.inj_iff.mp h) (by omega)
  have hσi1 : σ i1 = ⟨k, ha⟩ := by
    show σ2 (σ1 i1) = ⟨k, ha⟩
    rw [show σ1 i1 = ⟨k, ha⟩ from Equiv.swap_apply_left i1 ⟨k, ha⟩]
    exact Equiv.swap_apply_of_ne_of_ne hne' hne''
  have hσi2 : σ i2 = ⟨k + 1, hb⟩ := by
    show σ2 (σ1 i2) = ⟨k + 1, hb⟩
    exact Equiv.swap_apply_left p ⟨k + 1, hb⟩
  have := trkH4b_transport φ m N b M0 T E hk α u Gfun mfun hN hn hν hT hW hZ hs htT σ hσk
    hσlab (fun z y => G z (y i1) (y i2))
  simpa only [hσi1, hσi2] using this

end VPFPChaos.Tracking.H4.Close
