module

public import CoulombCutoff.Long.S1Intro.Visits
public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Long.S2Law.Deduction
public import CoulombCutoff.Long.S6Visits.Concentration
public import CoulombCutoff.Long.S6Visits.Grid
public import CoulombCutoff.Long.S6Visits.Flux
public import CoulombCutoff.Long.S6Visits.AssemblyAux

/-!
# Theorem 3 from the pieces of §6.1 (rev3 L2026-2133)

Realises the assembly of the proof of Theorem 3 ("Close encounters", `theo:visits`, L267-279;
proof §6.1, L2026-2133; node B.6.8, G41): the comparison with the cylinder tests, the sums of
their probabilities, the concentration of the counts, the deterministic grid and the choice of the
parameters.

Lean form:
* `visit_law_dStar`: for the parameters of §2.2 fixed (`LongData`: `κ`, a mollifier `ϕ`, an
  admissible `C_g`), with probability `≥ 1 - C N^{-D}`, on all closed `I ⊆ [0, T]` of length
  `≤ h₀`, `|C_I/(N² ε²) - 𝒜(I)| ≤ C d_*`. `h₀` depends only on the bound `G` of `‖∇E‖_∞` (it is
  the `h₀` of `cylinder_tests`), `C` on the data and `D`. Route: `eq:max` from Theorem 1 (the
  hypothesis `LongMainStatement`, with `D + 2` to pay for the union over the `O(d_*^{-2})` grid
  intervals) with constant `C_*`; `cylinder_tests` (B.6.3) with `C_*` gives `C₁, C₂, C₃, N₀`;
  `sum_cylinder_prob`, `endpoint_prob_le`, `slow_prob_le` (B.6.4); `pair_count_sum` (both signs)
  and `extra_count_sum` (B.6.5); `visit_grid`, `visit_grid_monotone` (B.6.6) with `h = h₀/2`,
  `d = d_*`, `α(t) = (π/2) ∫∫ |v - v'| f_t f_t'`, integrable by `collisionIntegrand_integrable`
  (B.6.1); the arithmetic `ε, η, η⁴/d_*, p d_*², 𝒜/N ≲ d_*` from `visit_parameters` and
  `pair_count_exponents` (B.6.2, B.6.5); `N < N₀` is absorbed in `C`.
* `visits_of_pieces`: Theorem 3 (`VisitsStatement`) from `visit_law_dStar`, choosing inside
  `κ := min(1/200000, ν)` (so `10κ/126 ≤ ν`, L2133 and `dStar_eq_rpow`), a mollifier
  (`exists_isMollifier`) and `C_g` (`exists_mollifierConstant`). This step is proved.

Differs from the paper: the paper's "with `C` as in that theorem" is the hypothesis
`LongMainStatement` (Theorem 1 is used only through `eq:max`); D3 (outer measure), D6 (`N ≥ 2`).
In the proof the event `eq:max` is used once with `D`, and the `D + 2` pays for the union of the
exceptional sets of `pair_count_sum`/`extra_count_sum` over the `≤ (M+1)² ≲ d_*^{-2} ≤ N` grid
intervals. Since `C` is chosen before `f`, the bounds `𝒜([0,T]) ≤ A` (number of grid cells, and
`𝒜/N ≤ A d_*` from `binom(N,2) = N(N-1)/2`) use `collisionRate_le_uniform` (AssemblyAux), derived
from the pieces at one fixed `N₁` instead of `eq:flux` for the (unique) solution; if no cutoff kernel
of constant `C₀` exists the statement is vacuous.

Main declarations: `visit_law_dStar`, `visits_of_pieces`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:visitlaw` with error `C d_*`** (rev3 L2026-2133, R3.6.3-R3.6.6; B.6.8, G41): the
assembly of §6.1 for fixed parameters of §2.2; see the module docstring for the route. -/
theorem visit_law_dStar (hmain : LongMainStatement) :
    ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
            C * dStar β κ N <
              |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
                  ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro G
  obtain ⟨h₀, hh₀, hcyl⟩ := cylinder_tests G
  refine ⟨h₀, hh₀, ?_⟩
  intro ω T β c κ W n fin ϕ Cg hdata C₀ D hD
  -- without a cutoff kernel of constant `C₀` the statement is vacuous
  by_cases hK : ∃ N : ℕ, 2 ≤ N ∧ ∃ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε
  swap
  · exact ⟨0, fun f _ _ _ _ N hN Kε hKε _ _ => absurd ⟨N, hN, Kε, hKε⟩ hK⟩
  -- the constants, chosen before the solution
  obtain ⟨A, hA⟩ := collisionRate_le_uniform hmain G hdata C₀ hK
  obtain ⟨Cs, hCs⟩ := hmain ω hdata.sign T hdata.time_pos β hdata.beta_mem c hdata.c_pos C₀ D 1
    hD one_pos W n fin hdata.datum
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, N₀, hcyl'⟩ := hcyl ω hdata.sign T hdata.time_pos β
    hdata.beta_mem c hdata.c_pos C₀ κ hdata.kappa_mem W n fin hdata.datum Cs
  obtain ⟨Csum, hsum⟩ := sum_cylinder_prob ω T β c κ W n fin ϕ Cg hdata C₁ C₂ h₀ hC₁ hC₂ hh₀
  obtain ⟨Cend, hend⟩ := endpoint_prob_le ω T β c κ W n fin ϕ Cg hdata
  obtain ⟨Csl, hslow⟩ := slow_prob_le ω T β c κ W n fin ϕ Cg hdata C₁ C₃ hC₁ hC₃
  obtain ⟨Cp, hpair⟩ := pair_count_sum ω T β c κ W n fin ϕ Cg hdata C₀ C₁ C₂ h₀ (D + 2) hC₁ hC₂
    hh₀ (by linarith)
  obtain ⟨Ce, hext⟩ := extra_count_sum ω T β c κ W n fin ϕ Cg hdata C₀ C₁ C₃ h₀ (D + 2) hC₁ hC₃
    hh₀ (by linarith)
  have hT := hdata.time_pos
  set A' : ℝ := max A 0 with hA'
  have hA'0 : 0 ≤ A' := le_max_right _ _
  set E : ℝ := A' + |Csum| + |Cp| + |Cend| + 3 * |Ce| + |Csl| * (2 * h₀ + 1) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  set R : ℝ := 2 * T / h₀ + A' + 2 with hR
  have hR0 : 0 < R := by rw [hR]; positivity
  set Q : ℝ := |Cs| + R ^ 2 * (2 * |Cp| + |Ce|) with hQ
  refine ⟨max (max (E + 2) Q) ((N₀ : ℝ) ^ D), ?_⟩
  set Cfin := max (max (E + 2) Q) ((N₀ : ℝ) ^ D) with hCfin
  intro f hf hf0 hdisp hG N hN Kε hKε Φ hΦ
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hdata.sign
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  have hsol : LongSolution ω T β c fin f φ := ⟨hf, hf0, hdisp, hφ⟩
  have := initialLaw_isProb_of_isLongDatum hdata.datum N
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0r : (0 : ℝ) < N := by linarith
  have hND : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hN0r _
  -- `N < N₀` is absorbed in the constant
  by_cases hNN₀ : N < N₀
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ (N₀ : ℝ) ^ D * (N : ℝ) ^ (-D) := by
      rw [Real.rpow_neg hN0r.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hN0r _)]
      exact Real.rpow_le_rpow hN0r.le (by exact_mod_cast hNN₀.le) hD.le
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hND.le)
  push Not at hNN₀
  -- the scales
  obtain ⟨hε0, hη0, hd0, hεη, hηd, hd1, hNη, hdN⟩ :=
    visit_scales hdata.beta_mem hdata.kappa_mem hN1
  have hH0 : 0 < visitStep β κ N := by unfold visitStep; positivity
  -- the density `α` of `𝒜`
  have hα0 := collisionDensity_nonneg hf.nonneg
  have hαint := collisionDensity_intervalIntegrable hdata.sign hT hdata.datum hf hf0
  have hAtot : ∫ t in (0 : ℝ)..T, collisionDensity f t ≤ A' :=
    (hA f hf hf0 hdisp hG).trans (le_max_left _ _)
  have h𝒜 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      0 ≤ collisionRate f (Set.Icc a b) ∧ collisionRate f (Set.Icc a b) ≤ A' := by
    intro a b ha hab hb
    rw [collisionRate_Icc_eq f hab]
    refine ⟨intervalIntegral.integral_nonneg hab (fun t _ => hα0 t), le_trans ?_ hAtot⟩
    exact intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall (fun t => hα0 t)) hαint
  -- one interval of length `≤ 2 h₀`, on the good event
  have key : ∀ Z₀ : Config N, (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
        phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
      Z₀ ∉ pairSumBad Φ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)) β κ Cp C₁ C₂ a b 1 →
      Z₀ ∉ pairSumBad Φ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)) β κ Cp C₁ C₂ a b (-1) →
      Z₀ ∉ extraSumBad Φ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)) β κ Ce C₁ C₃ a b →
      |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
          ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)| ≤
        E * dStar β κ N := by
    intro Z₀ hmax a b ha hab hb hlen hp1 hm1 hex
    obtain ⟨hlow, hup⟩ := hcyl' f φ hsol hG N hN hNN₀ Kε hKε Φ hΦ Z₀ hmax a b ha hab hb hlen
    have hlowR := (Nat.cast_le (α := ℝ)).2 hlow
    have hupR := (Nat.cast_le (α := ℝ)).2 hup
    push_cast at hlowR hupR
    simp only [pairSumBad, extraSumBad, Set.mem_ofPred_eq, not_lt, not_or] at hp1 hm1 hex
    obtain ⟨hea, heb, hes⟩ := hex
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hp1 hm1 hes
    have hsU := hsum f φ hsol N hN a b ha hab hb hlen 1 (by simp)
    have hsL := hsum f φ hsol N hN a b ha hab hb hlen (-1) (by simp)
    have haT : a ∈ Set.Icc (0 : ℝ) T := ⟨ha, hab.trans hb⟩
    have hbT : b ∈ Set.Icc (0 : ℝ) T := ⟨ha.trans hab, hb⟩
    have hKle : ((⌈(b - a) / visitStep β κ N⌉₊ : ℕ) : ℝ) ≤ 2 * h₀ / visitStep β κ N + 1 := by
      have h1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 hab) hH0.le)
      have h2 : (b - a) / visitStep β κ N ≤ 2 * h₀ / visitStep β κ N :=
        div_le_div_of_nonneg_right hlen hH0.le
      linarith
    have hstart : ∀ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
        partitionStart a (visitStep β κ N) k ∈ Set.Icc (0 : ℝ) T := by
      intro k hk
      rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hH0] at hk
      unfold partitionStart
      constructor
      · positivity
      · linarith
    have hmS := Finset.sum_le_card_nsmul (Finset.range ⌈(b - a) / visitStep β κ N⌉₊) _ _
      (fun k hk => hslow f φ hsol N hN _ (hstart k hk))
    rw [Finset.card_range, nsmul_eq_mul] at hmS
    have hmS0 : 0 ≤ ∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
        pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
          (partitionStart a (visitStep β κ N) k))
          (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N)) :=
      Finset.sum_nonneg fun k _ => measureReal_nonneg
    obtain ⟨h𝒜0, h𝒜A⟩ := h𝒜 a b ha hab hb
    exact visit_interval_estimate hNr hε0 hη0 hεη hηd hd1 (hNη.trans hηd) rfl hh₀.le hKle h𝒜0 h𝒜A
      hlowR hupR hm1 hp1 hea heb hes hsL hsU measureReal_nonneg
      (hend f φ hsol N hN a haT) measureReal_nonneg (hend f φ hsol N hN b hbT) hmS0 hmS
  -- the grid
  obtain ⟨M, s, hs0, hsM, hsmon, hcell, hMle⟩ :=
    visit_grid hT hα0 hαint (h := h₀ / 2) (d := dStar β κ N) (by positivity) hd0
  set P : Finset (ℕ × ℕ) := ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
    (fun p => p.1 ≤ p.2 ∧ s p.2 - s p.1 ≤ 2 * h₀) with hP
  have hgridpt : ∀ i j, i ≤ j → j ≤ M → 0 ≤ s i ∧ s i ≤ s j ∧ s j ≤ T := by
    intro i j hij hjM
    refine ⟨?_, grid_mono hsmon hij hjM, ?_⟩
    · rw [← hs0]; exact grid_mono hsmon (Nat.zero_le i) (hij.trans hjM)
    · rw [← hsM]; exact grid_mono hsmon hjM le_rfl
  have hS₀ := (hCs f hf hf0 hdisp φ hφ N hN Kε hKε Φ hΦ).2.1
  have hS₀' := hS₀.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self Cs) hND.le))
  refine le_trans (measure_le_of_cover (initialLaw fin N) P
    (fun p => pairSumBad Φ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)) β κ Cp C₁ C₂
        (s p.1) (s p.2) 1 ∪
      pairSumBad Φ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)) β κ Cp C₁ C₂
        (s p.1) (s p.2) (-1) ∪
      extraSumBad Φ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)) β κ Ce C₁ C₃
        (s p.1) (s p.2))
    (b := (2 * |Cp| + |Ce|) * (N : ℝ) ^ (-(D + 2))) hS₀' ?_ ?_) ?_
  · -- each grid interval
    intro p hp
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hi, hj⟩, hij, hlen⟩ := hp
    obtain ⟨hsi, hsij, hsj⟩ := hgridpt p.1 p.2 hij (by omega)
    have hp1 := hpair f φ hsol N hN Kε hKε Φ hΦ (s p.1) (s p.2) hsi hsij hsj hlen 1 (by simp)
    have hm1 := hpair f φ hsol N hN Kε hKε Φ hΦ (s p.1) (s p.2) hsi hsij hsj hlen (-1) (by simp)
    have hex := hext f φ hsol N hN Kε hKε Φ hΦ (s p.1) (s p.2) hsi hsij hsj hlen
    have hNp : 0 ≤ (N : ℝ) ^ (-(D + 2)) := (Real.rpow_pos_of_pos hN0r _).le
    calc initialLaw fin N (_ ∪ _ ∪ _)
        ≤ initialLaw fin N (_ ∪ _) + initialLaw fin N _ := measure_union_le _ _
      _ ≤ initialLaw fin N _ + initialLaw fin N _ + initialLaw fin N _ :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal (Cp * (N : ℝ) ^ (-(D + 2))) + ENNReal.ofReal (Cp * (N : ℝ) ^ (-(D + 2)))
            + ENNReal.ofReal (Ce * (N : ℝ) ^ (-(D + 2))) := add_le_add (add_le_add hp1 hm1) hex
      _ ≤ ENNReal.ofReal (|Cp| * (N : ℝ) ^ (-(D + 2))) +
            ENNReal.ofReal (|Cp| * (N : ℝ) ^ (-(D + 2))) +
            ENNReal.ofReal (|Ce| * (N : ℝ) ^ (-(D + 2))) := by
          gcongr <;> exact le_abs_self _
      _ = ENNReal.ofReal ((2 * |Cp| + |Ce|) * (N : ℝ) ^ (-(D + 2))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  · -- outside the exceptional sets, every interval is good
    intro Z₀ hZ hS
    obtain ⟨a, b, ha, hab, hb, hlen, hlt⟩ := hZ
    simp only [Set.mem_ofPred_eq, not_not] at hS
    by_contra hno
    push Not at hno
    have hgrid : ∀ i j, i ≤ j → j ≤ M → s j - s i ≤ 2 * h₀ →
        |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc (s i) (s j)) Z₀ : ℝ) /
            ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - ∫ t in (s i)..(s j), collisionDensity f t| ≤
          E * dStar β κ N := by
      intro i j hij hjM hlen'
      have hpP : (i, j) ∈ P := by
        simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hij, hlen'⟩
      have hnot := hno (i, j) hpP
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
      obtain ⟨hsi, hsij, hsj⟩ := hgridpt i j hij hjM
      have := key Z₀ hS.1 (s i) (s j) hsi hsij hsj hlen' h1 h2 h3
      rwa [collisionRate_Icc_eq f hsij] at this
    have hfin := visit_grid_monotone hT hh₀ hα0 hαint hd0 (mul_nonneg hE0 hd0.le)
      (Cnt := fun a b => (pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
        ((N : ℝ) ^ 2 * cutoffScale β N ^ 2))
      (fun a b => by positivity)
      (fun a b a' b' ha' hb' => div_le_div_of_nonneg_right
        (Nat.cast_le.2 (pairEncounterCount_mono Φ _ Z₀ ha' hb')) (by positivity))
      hs0 hsM hsmon hcell hgrid ha hab hb hlen
    rw [← collisionRate_Icc_eq f hab] at hfin
    have hC : (E + 2) * dStar β κ N ≤ Cfin * dStar β κ N :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hd0.le
    linarith
  · -- the total probability
    have hcard : (P.card : ℝ) ≤ R ^ 2 * N := by
      have h1 : P.card ≤ (M + 1) * (M + 1) := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_product, Finset.card_range]
      have h1' : (P.card : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
        rw [sq]; exact_mod_cast h1
      have hM : (M : ℝ) + 1 ≤ R / dStar β κ N := by
        have h2 : (∫ t in (0 : ℝ)..T, collisionDensity f t) / dStar β κ N ≤ A' / dStar β κ N :=
          div_le_div_of_nonneg_right hAtot hd0.le
        have h3 : T / (h₀ / 2) = 2 * T / h₀ := by field_simp
        have h5 : A' / dStar β κ N * dStar β κ N = A' := div_mul_cancel₀ _ hd0.ne'
        have h6 : (M : ℝ) + 1 ≤ 2 * T / h₀ + A' / dStar β κ N + 2 := by linarith
        have h7 : 0 ≤ 2 * T / h₀ := by positivity
        rw [le_div_iff₀ hd0, hR]
        calc ((M : ℝ) + 1) * dStar β κ N
            ≤ (2 * T / h₀ + A' / dStar β κ N + 2) * dStar β κ N :=
              mul_le_mul_of_nonneg_right h6 hd0.le
          _ = 2 * T / h₀ * dStar β κ N + A' + 2 * dStar β κ N := by rw [add_mul, add_mul, h5]
          _ ≤ 2 * T / h₀ + A' + 2 := by nlinarith
      calc (P.card : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := h1'
        _ ≤ (R / dStar β κ N) ^ 2 := pow_le_pow_left₀ (by positivity) hM 2
        _ = R ^ 2 * (dStar β κ N ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
        _ ≤ R ^ 2 * N := mul_le_mul_of_nonneg_left hdN (by positivity)
    have hpow : (N : ℝ) ^ (-(D + 2)) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹ := by
      rw [show -(D + 2) = -D + (-2 : ℝ) by ring, Real.rpow_add hN0r]
      congr 1
      rw [Real.rpow_neg hN0r.le, Real.rpow_two]
    have hNN : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hB0 : 0 ≤ 2 * |Cp| + |Ce| := by positivity
    calc |Cs| * (N : ℝ) ^ (-D) + P.card * ((2 * |Cp| + |Ce|) * (N : ℝ) ^ (-(D + 2)))
        ≤ |Cs| * (N : ℝ) ^ (-D) + R ^ 2 * N * ((2 * |Cp| + |Ce|) * (N : ℝ) ^ (-(D + 2))) := by
          gcongr
      _ = |Cs| * (N : ℝ) ^ (-D) + R ^ 2 * (2 * |Cp| + |Ce|) * (N : ℝ) ^ (-D) *
            ((N : ℝ) * ((N : ℝ) ^ 2)⁻¹) := by rw [hpow]; ring
      _ ≤ |Cs| * (N : ℝ) ^ (-D) + R ^ 2 * (2 * |Cp| + |Ce|) * (N : ℝ) ^ (-D) * 1 := by
          gcongr
      _ = Q * (N : ℝ) ^ (-D) := by rw [hQ]; ring
      _ ≤ Cfin * (N : ℝ) ^ (-D) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hND.le

/-- **Theorem 3 from the pieces of §6.1** (rev3 L2026-2133; B.1.4, B.6.8, G41): `κ`, `ϕ`, `C_g`
are chosen inside, with `10κ/126 ≤ ν`, and `d_* = N^{-δ_β + 10κ/126} ≤ N^{-δ_β + ν}`. -/
theorem visits_of_pieces (hmain : LongMainStatement) : VisitsStatement := by
  intro G
  obtain ⟨h₀, hh₀, hlaw⟩ := visit_law_dStar hmain G
  refine ⟨h₀, hh₀, ?_⟩
  intro ω hω T hT β hβ c hc C₀ D ν hD hν W n fin hfin
  set κ : ℝ := min (1 / 200000) ν with hκ
  have hκpos : 0 < κ := lt_min (by norm_num) hν
  have hκlt : κ < 1 / 100000 := (min_le_left _ _).trans_lt (by norm_num)
  have hκν : κ ≤ ν := min_le_right _ _
  obtain ⟨ϕ, hϕ⟩ := exists_isMollifier
  obtain ⟨Cg, hCg⟩ := exists_mollifierConstant hfin hϕ
  have hdata : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hω, hT, hβ, hc, ⟨hκpos, hκlt⟩, hfin, hϕ, hCg⟩
  obtain ⟨C, hC⟩ := hlaw ω T β c κ W n fin ϕ Cg hdata C₀ D hD
  refine ⟨max C 0, ?_⟩
  intro f hf hf0 hdisp hG N hN Kε hK Φ hΦ
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hd : dStar β κ N ≤ (N : ℝ) ^ (-deltaBeta β + ν) := by
    rw [dStar_eq_rpow β κ hN1]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hd0 : 0 ≤ dStar β κ N := by
    rw [dStar_eq_rpow β κ hN1]
    positivity
  calc initialLaw fin N {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
          max C 0 * (N : ℝ) ^ (-deltaBeta β + ν) <
            |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
                ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|}
      ≤ initialLaw fin N {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
          C * dStar β κ N <
            |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
                ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|} := by
        refine measure_mono fun Z₀ hZ => ?_
        obtain ⟨a, b, ha, hab, hb, hl, hlt⟩ := hZ
        refine ⟨a, b, ha, hab, hb, hl, lt_of_le_of_lt ?_ hlt⟩
        calc C * dStar β κ N ≤ max C 0 * dStar β κ N :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
          _ ≤ max C 0 * (N : ℝ) ^ (-deltaBeta β + ν) :=
              mul_le_mul_of_nonneg_left hd (le_max_right _ _)
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := hC f hf hf0 hdisp hG N hN Kε hK Φ hΦ
    _ ≤ ENNReal.ofReal (max C 0 * (N : ℝ) ^ (-D)) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end CoulombCutoff
