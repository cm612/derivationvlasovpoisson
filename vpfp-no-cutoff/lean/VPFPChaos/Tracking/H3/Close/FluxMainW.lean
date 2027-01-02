module

public import VPFPChaos.Tracking.H3.Close.FluxPairW

/-!
# H3 exterior exchangeability: marginal conversion and tail sum

This file proves the algebraic and marginal-change steps for the exact
weighted exterior profile `trkH3W_extProfile`:
* the number of tail labels `k ≤ j < n` is `n - k`;
* the `(k+1)`-projection is `Fin.append` of the `k`-projection with the first
  tail label;
* integration against the `(k+1)`-marginal density converts to integration in
  the retained configuration and one exterior variable;
* expanding the exterior flux and applying tail exchangeability.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.F3

/-- The number of tail labels `k ≤ j < n`. -/
lemma trkH3W_sum_tail_one (n k : ℕ) (hk : k ≤ n) :
    (∑ j : Fin n, if k ≤ (j : ℕ) then (1 : ℝ) else 0) = (n : ℝ) - (k : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if k ≤ i then (1 : ℝ) else 0) n]
  have hsum : (∑ i ∈ Finset.range n, (if k ≤ i then (1 : ℝ) else 0)) =
      ((Finset.range n).filter (fun i : ℕ => k ≤ i)).card := by
    rw [Finset.sum_boole]
  rw [hsum]
  have hfil : (Finset.range n).filter (fun i : ℕ => k ≤ i) = Finset.Ico k n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfil]
  simp [Nat.cast_sub hk]

/-- The `(k+1)`-projection splits as `Fin.append` of the `k`-projection and the
first tail label. -/
lemma trkH3W_proj_succ_append (n k : ℕ) (hk : k ≤ n) (hk1 : k + 1 ≤ n)
    (Z : Config n × Noise n → ℝ → Config n) (s : ℝ) (ω : Config n × Noise n) :
    trkH3_m6_proj n (k + 1) hk1 Z s ω =
      Fin.append (trkH3_m6_proj n k hk Z s ω)
        (fun _ : Fin 1 => Z ω s (trkH3W_kIdx hk1)) := by
  funext l
  induction l using Fin.lastCases with
  | last =>
      show Z ω s (Fin.castLE hk1 (Fin.last k)) =
        Fin.append (trkH3_m6_proj n k hk Z s ω)
          (fun _ : Fin 1 => Z ω s (trkH3W_kIdx hk1)) (Fin.last k)
      rw [trkH3W_append_last, trkH3W_castLE_last]
  | cast i =>
      show Z ω s (Fin.castLE hk1 i.castSucc) =
        Fin.append (trkH3_m6_proj n k hk Z s ω)
          (fun _ : Fin 1 => Z ω s (trkH3W_kIdx hk1)) i.castSucc
      have hc : i.castSucc = Fin.castAdd 1 i := by ext; simp
      rw [hc, Fin.append_left]
      have hcast : Fin.castLE hk1 (Fin.castAdd 1 i) = Fin.castLE hk i := by
        ext; simp
      rw [hcast]
      rfl

/-- Change of variables from the `(k+1)`-weighted marginal to its density on
`Fin (k+1) → Phase`. -/
lemma trkH3W_integral_hk_succ
    {T C0 m κ ν L0 C₀' t s : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {b M0 : ℝ}
    {E : ℝ → Pos → Pos} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hN : 2 ≤ N) (hL0 : 0 < L0)
    (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) (hk1 : k + 1 ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH3_Backward ν t E u Gfun)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2))
    {G : (Fin (k + 1) → Phase) → ℝ} (hG : Measurable G) :
    (∫ ω, G (trkH3_m6_proj n (k + 1) hk1 Z s ω)
        ∂(trkH3_m6_μw φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s)) =
      ∫ w : Fin (k + 1) → Phase,
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w * G w
        ∂(volume : Measure (Fin (k + 1) → Phase)) := by
  classical
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let μ1 : Measure (Config n × Noise n) :=
    trkH3_m6_μw φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
  let hd : (Fin (k + 1) → Phase) → ℝ :=
    trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
  have hrep := trkH3Fin_hk_density_rep (M0 := M0) (b := b) (L0 := L0)
    hT hm hκ hφ hL0 hN hIn hD hnlow hZ ht hB mfun hs hk1 hα
  have hdens_meas : Measurable hd :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E (k + 1) hk1 α u Gfun mfun
      fIn W Z t s
  have hdens_nn : ∀ w, 0 ≤ hd w :=
    trkSupport_trkH3_hdens_nonneg φ m N b M0 T E (k + 1) hk1 α u Gfun mfun
      fIn W Z t s
  have hZs_aem : AEMeasurable (fun ω : Config n × Noise n => Z ω s) P := by
    have hZf : ∀ᵐ ω ∂P, trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) := by
      filter_upwards [hZ] with ω hω
      exact ⟨hω.continuousOn, hω.noCollision, hω.position, hω.velocity⟩
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    exact trkF3_Z_slice_aemeasurable_ref (T := T) (C0 := C0) (m := m) (κ := κ)
      (ν := ν) (L0 := L0) (C₀' := C₀') (N := N) (n := n)
      hT hN hL0 hIn hnlow hD hZf hsT
  have hμ1_ac : μ1 ≪ P := withDensity_absolutelyContinuous P _
  have hZs_aem1 : AEMeasurable (fun ω : Config n × Noise n => Z ω s) μ1 :=
    hZs_aem.mono_ac hμ1_ac
  have hproj_aem : AEMeasurable (trkH3_m6_proj n (k + 1) hk1 Z s) μ1 := by
    refine aemeasurable_pi_iff.mpr fun i' => ?_
    exact (measurable_pi_apply (Fin.castLE hk1 i')).comp_aemeasurable hZs_aem1
  have hmap_eq : μ1.map (trkH3_m6_proj n (k + 1) hk1 Z s) =
      trkH3_hk φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s := rfl
  have hstep1 : (∫ ω, G (trkH3_m6_proj n (k + 1) hk1 Z s ω) ∂μ1) =
      ∫ w : Fin (k + 1) → Phase, G w
        ∂(volume : Measure (Fin (k + 1) → Phase)).withDensity
          (fun w => ENNReal.ofReal (hd w)) := by
    rw [← integral_map hproj_aem hG.aestronglyMeasurable]
    rw [hmap_eq, hrep]
  have hwd : (∫ w : Fin (k + 1) → Phase, G w
      ∂(volume : Measure (Fin (k + 1) → Phase)).withDensity
        (fun w => ENNReal.ofReal (hd w))) =
      ∫ w : Fin (k + 1) → Phase, hd w * G w
        ∂(volume : Measure (Fin (k + 1) → Phase)) := by
    calc (∫ w : Fin (k + 1) → Phase, G w
          ∂(volume : Measure (Fin (k + 1) → Phase)).withDensity
            (fun w => ENNReal.ofReal (hd w)))
        = ∫ w : Fin (k + 1) → Phase,
            (ENNReal.ofReal (hd w)).toReal • G w
            ∂(volume : Measure (Fin (k + 1) → Phase)) :=
          integral_withDensity_eq_integral_toReal_smul₀
            (ENNReal.measurable_ofReal.comp hdens_meas).aemeasurable
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) G
      _ = ∫ w : Fin (k + 1) → Phase, hd w * G w
            ∂(volume : Measure (Fin (k + 1) → Phase)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (hdens_nn w), smul_eq_mul]
  exact hstep1.trans hwd

/-- Expanding the exterior flux integral using tail exchangeability. -/
lemma trkH3W_fluxExt_integral_eq_tail
    {T C0 m κ ν L0 C₀' t s : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {b M0 : ℝ}
    {E : ℝ → Pos → Pos} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hN : 2 ≤ N) (hL0 : 0 < L0)
    (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) (hk1 : k + 1 ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH3_Backward ν t E u Gfun)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (i : Fin k) {Y : (Fin k → Phase) → Pos} (hYm : Measurable Y)
    (hYb : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖Y z‖ ≤ C) :
    (∫ ω, inner ℝ (trkH3_m6_fluxExt φ N k Z s hk ω i)
        (Y (trkH3_m6_proj n k hk Z s ω))
        ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)) =
      (((n : ℝ) - (k : ℝ)) / (N : ℝ)) *
        ∫ ω, inner ℝ (trkH3_A φ (trkH3_a N)
            ((Z ω s (Fin.castLE hk i)).1 - (Z ω s (trkH3W_kIdx hk1)).1))
            (Y (trkH3_m6_proj n k hk Z s ω))
          ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
  classical
  let μk : Measure (Config n × Noise n) :=
    trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  let kIdx : Fin n := trkH3W_kIdx hk1
  let F : Fin n → (Config n × Noise n) → ℝ := fun l ω =>
    inner ℝ (trkH3_A φ (trkH3_a N)
      ((Z ω s (Fin.castLE hk i)).1 - (Z ω s l).1))
      (Y (trkH3_m6_proj n k hk Z s ω))
  have hIntF : ∀ l : Fin n, Integrable (F l) μk := fun l =>
    trkH3W_tail_integrable (φ := φ) hφ hT hm hκ hN hL0 hIn hnlow hD hZ hk hB ht hs i l hYm hYb
  have hpoint : ∀ ω : Config n × Noise n,
      inner ℝ (trkH3_m6_fluxExt φ N k Z s hk ω i)
          (Y (trkH3_m6_proj n k hk Z s ω)) =
        (N : ℝ)⁻¹ * ∑ l : Fin n,
          if k ≤ (l : ℕ) then F l ω else 0 := by
    intro ω
    unfold trkH3_m6_fluxExt
    rw [real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : k ≤ (l : ℕ)
    · simp [hkl, F]
    · simp [hkl]
  have hHInt : ∀ l : Fin n, Integrable
      (fun ω : Config n × Noise n => if k ≤ (l : ℕ) then F l ω else 0) μk := by
    intro l
    by_cases hkl : k ≤ (l : ℕ)
    · simpa [hkl] using hIntF l
    · simpa [hkl] using (integrable_zero ℝ ℝ μk)
  have hsumInt : (∫ ω, (fun ω : Config n × Noise n =>
        ∑ l : Fin n, if k ≤ (l : ℕ) then F l ω else 0) ω ∂μk) =
      ∑ l : Fin n, ∫ ω, (if k ≤ (l : ℕ) then F l ω else 0) ∂μk := by
    simpa using (integral_finsetSum (μ := μk) (s := (Finset.univ : Finset (Fin n)))
      (f := fun (l : Fin n) (ω : Config n × Noise n) =>
        if k ≤ (l : ℕ) then F l ω else 0)
      (fun l _ => hHInt l))
  have hfirst : (∫ ω, inner ℝ (trkH3_m6_fluxExt φ N k Z s hk ω i)
        (Y (trkH3_m6_proj n k hk Z s ω)) ∂μk) =
      (N : ℝ)⁻¹ * ∑ l : Fin n,
        ∫ ω, (if k ≤ (l : ℕ) then F l ω else 0) ∂μk := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
    rw [integral_const_mul]
    exact congrArg ((N : ℝ)⁻¹ * ·) hsumInt
  have htail : (∑ l : Fin n, ∫ ω, (if k ≤ (l : ℕ) then F l ω else 0) ∂μk) =
      ((n : ℝ) - (k : ℝ)) * ∫ ω, F kIdx ω ∂μk := by
    have hterm : ∀ l : Fin n,
        (∫ ω, (if k ≤ (l : ℕ) then F l ω else 0) ∂μk) =
          if k ≤ (l : ℕ) then ∫ ω, F kIdx ω ∂μk else 0 := by
      intro l
      by_cases hkl : k ≤ (l : ℕ)
      · simp only [hkl, if_true, Pi.zero_apply]
        exact trkH3W_tail_integral_swap (φ := φ) (t := t) (s := s)
          hT hN hL0 hIn hnlow hD hZ hk hk1
          (α := α) (u := u) (Gfun := Gfun) (mfun := mfun) ht hs i l hkl Y
      · simp [hkl]
    calc (∑ l : Fin n, ∫ ω, (if k ≤ (l : ℕ) then F l ω else 0) ∂μk)
        = ∑ l : Fin n, if k ≤ (l : ℕ) then ∫ ω, F kIdx ω ∂μk else 0 :=
          Finset.sum_congr rfl fun l _ => hterm l
      _ = (∑ l : Fin n, if k ≤ (l : ℕ) then (1 : ℝ) else 0) *
            ∫ ω, F kIdx ω ∂μk := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hkl : k ≤ (l : ℕ) <;> simp [hkl]
      _ = ((n : ℝ) - (k : ℝ)) * ∫ ω, F kIdx ω ∂μk := by
          rw [trkH3W_sum_tail_one n k hk]
  rw [hfirst, htail]
  ring

/-- The level-`k+1` projection agrees with the level-`k` projection on retained labels. -/
lemma trkH3W_proj_castSucc {n k : ℕ} (hk : k ≤ n) (hk1 : k + 1 ≤ n)
    (Z : Config n × Noise n → ℝ → Config n) (s : ℝ)
    (ω : Config n × Noise n) (i : Fin k) :
    trkH3_m6_proj n (k + 1) hk1 Z s ω i.castSucc =
      trkH3_m6_proj n k hk Z s ω i := by
  unfold trkH3_m6_proj
  rw [trkH3W_castLE_castSucc hk hk1 i]

/-- The last projected label is the extra tail particle. -/
lemma trkH3W_proj_last {n k : ℕ} (hk1 : k + 1 ≤ n)
    (Z : Config n × Noise n → ℝ → Config n) (s : ℝ)
    (ω : Config n × Noise n) :
    trkH3_m6_proj n (k + 1) hk1 Z s ω (Fin.last k) =
      Z ω s (trkH3W_kIdx hk1) := by
  unfold trkH3_m6_proj
  rw [trkH3W_castLE_last]

end VPFPChaos.Tracking.H3Close
