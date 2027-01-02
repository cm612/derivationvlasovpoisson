module

public import VPFPChaos.Tracking.H4.Close.DRef

/-!
# Family combinator and pointwise transfer for the density construction

`trkH4d_fam_all` applies the abstract family lemma `trkH4d_family` to a whole indexed family of
test densities with one reference. The pointwise lemmas identify the sample integrands of the
solution (weight, source, flux vector, sub-configuration) with the regular ones on the support of the
killed weight, for times in `[0,t]`.

Main declarations: `trkH4d_fam_all`, `trkH4d_pt_weight`, `trkH4d_pt_src`, `trkH4d_pt_flux`,
`trkH4d_pt_bound`, `trkH4d_inner_eq_sum`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2.Close VPFPChaos.Tracking.H2

/-- The standard basis vectors of the position space. -/
noncomputable def trkH4d_e (l : Fin 3) : Pos := EuclideanSpace.single l (1 : ℝ)

/-- Parseval in the position space: the inner product is the sum of the coordinate products. -/
lemma trkH4d_inner_eq_sum (V W : Pos) :
    inner ℝ V W = ∑ l : Fin 3, inner ℝ (trkH4d_e l) V * inner ℝ (trkH4d_e l) W := by
  have h1 : ∀ (X : Pos) (l : Fin 3), inner ℝ (trkH4d_e l) X = X l := fun X l => by
    simp [trkH4d_e, EuclideanSpace.inner_single_left]
  simp only [h1, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- A whole indexed family of test densities with a common reference. -/
theorem trkH4d_fam_all {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} {k : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (t c : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (X : ℝ × Ω → (Fin k → Phase)) (hX : Measurable X)
    (G : ℝ × Ω → ℝ) (hG : Measurable G) (hG0 : ∀ p, 0 ≤ G p)
    (F : ι → ℝ × Ω → ℝ) (hF : ∀ j, Measurable (F j)) (hF0 : ∀ j p, 0 ≤ F j p)
    (hFG : ∀ j, ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) t, F j (s, ω) ≤ c * G (s, ω))
    (K : Set (Fin k → Phase)) (hK : MeasurableSet K) (hKfin : volume K ≠ ⊤)
    (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (hle : ∀ s ∈ Icc (0 : ℝ) t,
      (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map (fun ω => X (s, ω)) ≤ D • volume)
    (hK0 : ∀ s ∈ Icc (0 : ℝ) t,
      (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map (fun ω => X (s, ω)) Kᶜ = 0) :
    ∃ g : ι → ℝ → (Fin k → Phase) → ℝ, ∀ j,
      Measurable (fun p : ℝ × (Fin k → Phase) => g j p.1 p.2) ∧
      (∀ s z, 0 ≤ g j s z ∧ g j s z ≤ (ENNReal.ofReal c * D).toReal) ∧
      (∀ s z, z ∉ K → g j s z = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) t,
        trkH4d_pf P X (F j) s = volume.withDensity (fun z => ENNReal.ofReal (g j s z))) ∧
      ∀ s ∈ Icc (0 : ℝ) t, ∀ ψ : (Fin k → Phase) → ℝ, Measurable ψ → (∃ C : ℝ, ∀ z, |ψ z| ≤ C) →
        Integrable (fun z => ψ z * g j s z) ∧
        Integrable (fun ω => F j (s, ω) * ψ (X (s, ω))) P ∧
        ∫ z, ψ z * g j s z = ∫ ω, F j (s, ω) * ψ (X (s, ω)) ∂P := by
  have key := fun j => trkH4d_family P t c ht hc X hX G (F j) hG (hF j) hG0 (hF0 j) (hFG j)
    K hK hKfin D hD hle hK0
  choose g hg using key
  exact ⟨g, hg⟩

/-- The killed weight of the solution equals the killed weight of the reference, pointwise on `[0,t]`. -/
lemma trkH4d_pt_weight {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n k : ℕ}
    (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hk : k ≤ n) {α t : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} (htT : t ≤ T)
    (Z : Config n × Noise n → ℝ → Config n) (ω : Config n × Noise n)
    (hω : ∀ s ∈ Icc (0 : ℝ) T,
      (trkH2_chi φ m N b M0 T E (Z ω) s = 1 ↔
          ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) ∧
        (ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω →
          Z ω s = trkH2a_R N n hN0 hn ν hν ω s.toNNReal))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
        = trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun (s, ω) ∧
      (trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun (s, ω) ≠ 0 →
        Z ω s = trkH4d_zR N n hN0 hn ν hν ω s) := by
  obtain ⟨h1, h2⟩ := trkH4d_weight_eq hN0 hn hν hk hs.1 hs.2 htT ω hω
  unfold trkH4d_Wcl
  dsimp only
  rw [trkH4d_clamp_eq hs]
  exact ⟨h1, fun h => h2 h⟩

/-- The sub-configuration of the solution is the reference one, on the killed support. -/
lemma trkH4d_sub_eq {n k : ℕ} (hk : k ≤ n) (N : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ)
    (hν : 0 < ν) {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (ω : Config n × Noise n)
    (Z : Config n × Noise n → ℝ → Config n) (hZ : Z ω s = trkH4d_zR N n hN0 hn ν hν ω s) :
    (fun l : Fin k => Z ω s (Fin.castLE hk l)) = trkH4d_Xs hk N hN0 hn ν hν t (s, ω) := by
  unfold trkH4d_Xs trkH4d_Rcl trkH2_sub
  dsimp only
  rw [trkH4d_clamp_eq hs, hZ]
  rfl

/-- The source of the solution equals the frozen reference source, on the killed support. -/
lemma trkH4d_srcCl_eq {φ : Pos → ℝ} {N : ℕ} {ν : ℝ} {E : ℝ → Pos → Pos} {n k : ℕ}
    (hk : k ≤ n) {α t : ℝ} {Gfun : ℝ → Phase → Pos} (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (ω : Config n × Noise n) :
    trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν (s, ω)
      = trkH2_sourceAt φ N ν E k hk α Gfun s (trkH4d_zR N n hN0 hn ν hν ω s) := by
  unfold trkH4d_srcCl trkH4d_Rcl trkH4d_zR
  dsimp only
  rw [trkH4d_clamp_eq hs]

/-- The flux vector of the reference equals the frozen flux vector of the regular configuration. -/
lemma trkH4d_Vp_eq {φ : Pos → ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n k : ℕ} (hk : k ≤ n)
    {t : ℝ} (i : Fin k) (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) t) (ω : Config n × Noise n) :
    trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω) = trkH2_Vfro φ N E hk i s (trkH4d_zR N n hN0 hn ν hν ω s) := by
  unfold trkH4d_Vp trkH4d_Rcl trkH4d_zR
  dsimp only
  rw [trkH4d_clamp_eq hs]

/-- The weight-times-source integrand of the absolute source pairing equals the reference one. -/
lemma trkH4d_pt_src {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} (hk : k ≤ n) (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} (htT : t ≤ T)
    (Z : Config n × Noise n → ℝ → Config n) (ω : Config n × Noise n)
    (hω : ∀ s ∈ Icc (0 : ℝ) T,
      (trkH2_chi φ m N b M0 T E (Z ω) s = 1 ↔
          ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) ∧
        (ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω →
          Z ω s = trkH2a_R N n hN0 hn ν hν ω s.toNNReal))
    (ψ : (Fin k → Phase) → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
        * |trkH2_source φ N ν E k hk α u Gfun Z s ω|
        * |ψ (fun l : Fin k => Z ω s (Fin.castLE hk l))|
      = trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun (s, ω)
        * |trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν (s, ω)|
        * |ψ (trkH4d_Xs hk N hN0 hn ν hν t (s, ω))| := by
  obtain ⟨hw, hZ⟩ := trkH4d_pt_weight hN0 hn hν hk htT Z ω hω hs
  rw [hw]
  by_cases hG : trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun (s, ω) = 0
  · rw [hG]
    simp
  · have hZs := hZ hG
    have hsrc : trkH2_source φ N ν E k hk α u Gfun Z s ω
        = trkH2_sourceAt φ N ν E k hk α Gfun s (trkH4d_zR N n hN0 hn ν hν ω s) := by
      rw [trkH4d_source_eq (m := m) (b := b) (M0 := M0) (T := T) hk Z s ω, hZs]
    rw [hsrc, ← trkH4d_srcCl_eq hk hN0 hn hν hs ω, trkH4d_sub_eq hk N hN0 hn ν hν hs ω Z hZs]

/-- The flux integrand of the solution equals the reference flux integrand, on the killed support. -/
lemma trkH4d_pt_flux {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} (hk : k ≤ n) (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} (htT : t ≤ T)
    (Z : Config n × Noise n → ℝ → Config n) (ω : Config n × Noise n)
    (hω : ∀ s ∈ Icc (0 : ℝ) T,
      (trkH2_chi φ m N b M0 T E (Z ω) s = 1 ↔
          ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) ∧
        (ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω →
          Z ω s = trkH2a_R N n hN0 hn ν hν ω s.toNNReal))
    (i : Fin k) (Ψ : (Fin k → Phase) → Pos) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
        * inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)
            + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
                trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
          (Ψ (fun l : Fin k => Z ω s (Fin.castLE hk l)))
      = trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun (s, ω)
        * inner ℝ (trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω)) (Ψ (trkH4d_Xs hk N hN0 hn ν hν t (s, ω))) := by
  obtain ⟨hw, hZ⟩ := trkH4d_pt_weight hN0 hn hν hk htT Z ω hω hs
  rw [hw]
  by_cases hG : trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun (s, ω) = 0
  · rw [hG]
    simp
  · have hZs := hZ hG
    rw [trkH4d_Vfro_eq hk Z s ω i, trkH4d_sub_eq hk N hN0 hn ν hν hs ω Z hZs, trkH4d_Vp_eq hk i hN0 hn hν hs ω, hZs]

/-- On the killed support, the source and the flux vector are bounded by the constants. -/
lemma trkH4d_pt_bound {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} (hk : k ≤ n) (hN : 2 ≤ N) (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hφ : trkH2_Mollifier φ)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {Mg : ℝ}
    (hMg : ∀ s ∈ Icc (0 : ℝ) t, ∀ w : Phase, ‖Gfun s w‖ ≤ Mg) (htT : t ≤ T)
    (Z : Config n × Noise n → ℝ → Config n) (ω : Config n × Noise n)
    (hω : ∀ s ∈ Icc (0 : ℝ) T,
      (trkH2_chi φ m N b M0 T E (Z ω) s = 1 ↔
          ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) ∧
        (ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω →
          Z ω s = trkH2a_R N n hN0 hn ν hν ω s.toNNReal))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t)
    (hG : trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun (s, ω) ≠ 0) :
    |trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν (s, ω)| ≤ trkH4d_Cs α ν N n k (trkH2_B b N) Mg ∧
      ∀ i : Fin k, ‖trkH4d_Vp φ N E hk i t hN0 hn ν hν (s, ω)‖ ≤ trkH4d_Cv (trkH2_B b N) N n := by
  have hw : trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t s u mfun ω ≠ 0 := by
    unfold trkH4d_Wcl at hG
    dsimp only at hG
    rw [trkH4d_clamp_eq hs] at hG
    exact hG
  obtain ⟨hsep, hBc⟩ := trkH4d_alive_R hN0 hn hν Z ω hω hs.1 (hs.2.trans htT) hw
  have hNr : 2 ≤ N := hN
  have hzR : trkH4d_zR N n hN0 hn ν hν ω s = trkH4d_zR N n hN0 hn ν hν ω s := rfl
  have hB0 : 0 ≤ trkH2_B b N := by
    have := hBc ⟨0, hn⟩
    exact (norm_nonneg _).trans this
  have hMg0 : 0 ≤ Mg := by
    have := hMg s hs ⟨0, 0⟩
    exact (norm_nonneg _).trans this
  refine ⟨?_, fun i => ?_⟩
  · rw [trkH4d_srcCl_eq hk hN0 hn hν hs ω]
    exact trkH4d_src_le hφ hNr hk hB0 hMg0 (hMg s hs) _ hsep hBc
  · rw [trkH4d_Vp_eq hk i hN0 hn hν hs ω]
    exact trkH4d_V_le hφ hNr hk _ i hsep hBc

end VPFPChaos.Tracking.H4.Close
