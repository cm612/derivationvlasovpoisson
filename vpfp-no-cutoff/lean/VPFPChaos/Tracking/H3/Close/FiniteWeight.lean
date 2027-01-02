module

public import VPFPChaos.Tracking.H3.Close.FiniteBase
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux
public import VPFPChaos.Tracking.H3.ANorm
public import VPFPChaos.Tracking.H3.H3InitialZeroAux
public import VPFPChaos.Tracking.P3ProjectionClause
public import VPFPChaos.Tracking.H3.FluxH3

/-!
# H3 finite-input pointwise bounds

Pointwise bounds on the stopped exponential weight and on the energy/weight factors
appearing in the finite-moment residual, all on the stopped region where `χ = 1` and
the phases stay in the compact ball with separated positions.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos VPFPChaos.Tracking VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support

/-- A uniform upper bound for the stopped exponential weight, depending only on
`N, n, T, b`, the bounds `Mu, Mg` for `u, G` and `|mfun t|`. -/
noncomputable def trkH3Fin_Cwt (N n : ℕ) (T b Mu Mg mfun : ℝ) : ℝ :=
  let A : ℝ := max 1 ((trkH3_a N) ^ 2)
  A * ((n : ℝ) * (Mu + |mfun|)) + A * (T * ((n : ℝ) * (trkH3_B b N * Mg)))

/-- The stopped exponential weight is bounded by `exp (trkH3Fin_Cwt ...)`. -/
lemma trkH3Fin_weight_le_exp
    {φ : Pos → ℝ} {m : ℝ} {N n : ℕ} {k : ℕ} (hk : k ≤ n)
    {ν b M0 T t s α : ℝ}
    {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    {mfun : ℝ → ℝ} {Z : Config n × Noise n → ℝ → Config n}
    (hN : 2 ≤ N) (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2))
    {Mu Mg : ℝ} (hMu : 0 ≤ Mu) (hMg : 0 ≤ Mg)
    (hu : ∀ r ∈ Icc (0 : ℝ) t, ∀ z : Phase, |u r z| ≤ Mu)
    (hG : ∀ r ∈ Icc (0 : ℝ) t, ∀ z : Phase, ‖Gfun r z‖ ≤ Mg)
    (ω : Config n × Noise n) :
    trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω ≤
      Real.exp (trkH3Fin_Cwt N n T b Mu Mg (mfun t)) := by
  classical
  by_cases hlt : s < trkH3_tau φ m N b M0 T E (Z ω)
  · have hchi : trkH3_chi φ m N b M0 T E (Z ω) s = 1 := by
      unfold trkH3_chi
      simp [hlt]
    set A : ℝ := max 1 ((trkH3_a N) ^ 2) with hAdef
    have hA0 : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
    have hαabs : |α| ≤ A := by
      rcases hα with h | h | h
      · simp [h, hAdef]
      · rw [h, abs_of_nonneg (sq_nonneg _)]
        exact le_max_right _ _
      · rw [h, abs_neg, abs_of_nonneg (sq_nonneg _)]
        exact le_max_right _ _
    have hBnn : 0 ≤ trkH3_B b N := by
      unfold trkH3_B
      exact mul_nonneg (trkH3_a_pos hN).le (Real.exp_pos _).le
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, le_trans hs.2 ht.2⟩
    have hwt : trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω =
        Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
            (u s (Z ω s j) - mfun t) else 0)
          - α * ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
            inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j) (Gfun r (Z ω r j))) := by
      unfold trkH3_weight
      simp [hchi, hAdef]
    rw [hwt]
    refine Real.exp_le_exp.mpr ?_
    let S1 : ℝ := ∑ j : Fin n, if k ≤ (j : ℕ) then
      (u s (Z ω s j) - mfun t) else 0
    let S2 : ℝ := ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
      inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j) (Gfun r (Z ω r j))
    have hS1 : |S1| ≤ (n : ℝ) * (Mu + |mfun t|) := by
      dsimp [S1]
      calc |∑ j : Fin n, (if k ≤ (j : ℕ) then
              (u s (Z ω s j) - mfun t) else 0)|
          ≤ ∑ j : Fin n, |if k ≤ (j : ℕ) then
              (u s (Z ω s j) - mfun t) else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (Mu + |mfun t|) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj : k ≤ (j : ℕ)
            · rw [if_pos hj]
              calc |u s (Z ω s j) - mfun t|
                  ≤ |u s (Z ω s j)| + |mfun t| := abs_sub _ _
                _ ≤ Mu + |mfun t| := by
                    have h1 := hu s hs (Z ω s j)
                    linarith
            · rw [if_neg hj]
              simp only [abs_zero]
              positivity
        _ = (n : ℝ) * (Mu + |mfun t|) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hS2 : |S2| ≤ T * ((n : ℝ) * (trkH3_B b N * Mg)) := by
      dsimp [S2]
      have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := s) (C := (n : ℝ) * (trkH3_B b N * Mg))
        (f := fun r : ℝ => ∑ j : Fin n,
          inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j) (Gfun r (Z ω r j))) ?_
      · calc |∫ r in (0 : ℝ)..s, ∑ j : Fin n,
            inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j) (Gfun r (Z ω r j))|
            = ‖∫ r in (0 : ℝ)..s, ∑ j : Fin n,
              inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j)
                (Gfun r (Z ω r j))‖ := by rw [Real.norm_eq_abs]
          _ ≤ ((n : ℝ) * (trkH3_B b N * Mg)) * |s - 0| := hInt
          _ = ((n : ℝ) * (trkH3_B b N * Mg)) * s := by
              rw [sub_zero, abs_of_nonneg hs.1]
          _ ≤ ((n : ℝ) * (trkH3_B b N * Mg)) * T := by
              refine mul_le_mul_of_nonneg_left ?_ ?_
              · exact le_trans hs.2 ht.2
              · exact mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hBnn hMg)
          _ = T * ((n : ℝ) * (trkH3_B b N * Mg)) := by ring
      · intro r hr
        have hr' := hr
        rw [Set.uIoc_of_le hs.1] at hr'
        have hrIccs : r ∈ Icc (0 : ℝ) s := ⟨le_of_lt hr'.1, hr'.2⟩
        have hrIccT : r ∈ Icc (0 : ℝ) T := ⟨hrIccs.1, le_trans hrIccs.2 (le_trans hs.2 ht.2)⟩
        have hrTt : r ∈ Icc (0 : ℝ) t := ⟨hrIccs.1, le_trans hrIccs.2 hs.2⟩
        have hχr : trkH3_chi φ m N b M0 T E (Z ω) r = 1 := by
          unfold trkH3_chi
          have hrt : r < trkH3_tau φ m N b M0 T E (Z ω) :=
            lt_of_le_of_lt hrIccs.2 hlt
          simp [hrt]
        have hcb := (trkH3Fin_bounds_of_chi (φ := φ) (m := m) (N := N) (b := b)
          (M0 := M0) (T := T) (E := E) (n := n) (Z := Z ω) hrIccT hχr).1
        calc ‖∑ j : Fin n, inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j)
              (Gfun r (Z ω r j))‖
            ≤ ∑ j : Fin n, ‖inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j)
                (Gfun r (Z ω r j))‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin n, (trkH3_B b N * Mg) := by
              refine Finset.sum_le_sum fun j _ => ?_
              calc ‖inner ℝ (trkH3_c φ (trkH3_a N) N E (Z ω) r j)
                    (Gfun r (Z ω r j))‖
                  ≤ ‖trkH3_c φ (trkH3_a N) N E (Z ω) r j‖ *
                      ‖Gfun r (Z ω r j)‖ := norm_inner_le_norm _ _
                _ ≤ trkH3_B b N * Mg := by
                    exact mul_le_mul (hcb j) (hG r hrTt (Z ω r j)) (norm_nonneg _) hBnn
          _ = (n : ℝ) * (trkH3_B b N * Mg) := by
              simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hterm1 : α * S1 ≤ A * ((n : ℝ) * (Mu + |mfun t|)) := by
      calc α * S1 ≤ |α * S1| := le_abs_self _
        _ = |α| * |S1| := abs_mul _ _
        _ ≤ A * ((n : ℝ) * (Mu + |mfun t|)) :=
            mul_le_mul hαabs hS1 (abs_nonneg _) hA0
    have hterm2 : -(α * S2) ≤ A * (T * ((n : ℝ) * (trkH3_B b N * Mg))) := by
      calc -(α * S2) ≤ |α * S2| := neg_le_abs _
        _ = |α| * |S2| := abs_mul _ _
        _ ≤ A * (T * ((n : ℝ) * (trkH3_B b N * Mg))) :=
            mul_le_mul hαabs hS2 (abs_nonneg _) hA0
    have hcomb : α * S1 - α * S2 ≤
        trkH3Fin_Cwt N n T b Mu Mg (mfun t) := by
      unfold trkH3Fin_Cwt
      dsimp only
      rw [show α * S1 - α * S2 = α * S1 + (-(α * S2)) by ring]
      exact add_le_add hterm1 hterm2
    exact hcomb
  · have hchi0 : trkH3_chi φ m N b M0 T E (Z ω) s = 0 := by
      unfold trkH3_chi
      simp [hlt]
    have hwt0 : trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω = 0 := by
      unfold trkH3_weight
      simp [hchi0]
    rw [hwt0]
    exact (Real.exp_pos _).le

/-- The phase-space box of the stopped region: positions `≤ N^J` and velocities `≤ N`. -/
noncomputable def trkH3Fin_box (N : ℕ) (m : ℝ) : Set Phase :=
  Metric.closedBall (0 : Pos) ((N : ℝ) ^ (trkH3_J m)) ×ˢ
    Metric.closedBall (0 : Pos) (N : ℝ)

/-- The phase-space box is measurable. -/
lemma trkH3Fin_box_measurable (N : ℕ) (m : ℝ) :
    MeasurableSet (trkH3Fin_box N m) :=
  measurableSet_closedBall.prod measurableSet_closedBall

/-- Cylinder set: the first `l` coordinates lie in `A`, the remaining ones in `B`. -/
def trkH3Fin_cyl (n l : ℕ) (hl : l ≤ n) (A : Set (Fin l → Phase)) (B : Set Phase) :
    Set (Config n) :=
  {z | (fun i : Fin l => z (Fin.castLE hl i)) ∈ A ∧
    ∀ i : Fin n, l ≤ i.val → z i ∈ B}

/-- The cylinder set is measurable. -/
lemma trkH3Fin_cyl_measurable {n l : ℕ} {hl : l ≤ n}
    {A : Set (Fin l → Phase)} (hA : MeasurableSet A)
    {B : Set Phase} (hB : MeasurableSet B) :
    MeasurableSet (trkH3Fin_cyl n l hl A B) := by
  have hproj : Measurable (fun z : Config n => fun i : Fin l => z (Fin.castLE hl i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castLE hl i)
  have h1 : MeasurableSet {z : Config n |
      (fun i : Fin l => z (Fin.castLE hl i)) ∈ A} := hA.preimage hproj
  have h2 : MeasurableSet {z : Config n | ∀ i : Fin n, l ≤ i.val → z i ∈ B} := by
    have hset : {z : Config n | ∀ i : Fin n, l ≤ i.val → z i ∈ B} =
        ⋂ i : Fin n, if l ≤ i.val then {z : Config n | z i ∈ B} else Set.univ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h i
        by_cases hi : l ≤ i.val
        · simp [hi, h i hi]
        · simp [hi]
      · intro h i hi
        have := h i
        simpa [hi] using this
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : l ≤ i.val
    · simp only [hi, if_true]
      exact hB.preimage (measurable_pi_apply i)
    · simp only [hi, if_false]
      exact MeasurableSet.univ
  exact h1.inter h2

/-- The stopped support of the `l`-particle marginal: all phases in the box with
pairwise separated positions. -/
def trkH3Fin_support (N : ℕ) (m : ℝ) (l : ℕ) : Set (Fin l → Phase) :=
  {z | (∀ i : Fin l, z i ∈ trkH3Fin_box N m) ∧
    ∀ i j : Fin l, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖}

/-- The stopped support is measurable. -/
lemma trkH3Fin_support_measurable (N : ℕ) (m : ℝ) (l : ℕ) :
    MeasurableSet (trkH3Fin_support N m l) := by
  have hbox : MeasurableSet {z : Fin l → Phase | ∀ i : Fin l, z i ∈ trkH3Fin_box N m} := by
    have hset : {z : Fin l → Phase | ∀ i : Fin l, z i ∈ trkH3Fin_box N m} =
        ⋂ i : Fin l, {z | z i ∈ trkH3Fin_box N m} := by ext z; simp
    rw [hset]
    exact MeasurableSet.iInter fun i =>
      (trkH3Fin_box_measurable N m).preimage (measurable_pi_apply i)
  have hpow : ((N : ℝ) ^ (-4 : ℝ)) = (((N : ℝ) ^ 4)⁻¹) := by
    rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg N)]
    norm_num
  have hsep : MeasurableSet {z : Fin l → Phase |
      ∀ i j : Fin l, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖} := by
    have hset : {z : Fin l → Phase |
        ∀ i j : Fin l, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖} =
        ⋂ i : Fin l, ⋂ j : Fin l,
          if i = j then Set.univ else
            {z : Fin l → Phase | (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_univ]
      constructor
      · intro h i j
        by_cases hij : i = j
        · simp [hij]
        · have := h i j hij
          rw [hpow] at this
          simpa [hij, hpow] using this
      · intro h i j hij
        have := h i j
        have h' := h i j
        simp only [hij, if_false] at h'
        simpa [hpow] using h'
    rw [hset]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, if_false]
      have hcont : Continuous (fun z : Fin l → Phase =>
          ‖(z i).1 - (z j).1‖) :=
        ((continuous_fst.comp (continuous_apply i)).sub
          (continuous_fst.comp (continuous_apply j))).norm
      exact measurableSet_lt measurable_const hcont.measurable
  exact hbox.inter hsep

/-- On the stopped support the energy `𝔥_l` is bounded by a constant depending only
on `N` and `l`. -/
lemma trkH3Fin_Hk_le_on_support
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} (hm : 3 < m) {N l : ℕ}
    (hN : 2 ≤ N) {z : Fin l → Phase} (hz : z ∈ trkH3Fin_support N m l) :
    trkH3_Hk φ N l z ≤
      (l : ℝ) * (N : ℝ) ^ 2 + 2 * (l : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 ≤ trkH3_a N := (trkH3_a_pos hN).le
  have hkin : (∑ i : Fin l, ‖(z i).2‖ ^ 2) ≤ (l : ℝ) * (N : ℝ) ^ 2 := by
    calc (∑ i : Fin l, ‖(z i).2‖ ^ 2)
        ≤ ∑ _i : Fin l, (N : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hv : ‖(z i).2‖ ≤ (N : ℝ) := by
            have hmem := (hz.1 i).2
            exact mem_closedBall_zero_iff.mp hmem
          exact pow_le_pow_left₀ (norm_nonneg _) hv 2
      _ = (l : ℝ) * (N : ℝ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hpair : ∀ i j : Fin l, i < j → trkH3_g φ (trkH3_a N) ((z i).1 - (z j).1) ≤
      (N : ℝ) ^ 4 := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hsep : (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖ := hz.2 i j hne
    have hNinv : (N : ℝ) ^ (-4 : ℝ) = (((N : ℝ) ^ 4)⁻¹) := by
      rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg hNpos.le]
      norm_num
    have hNinv_pos : 0 < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hxpos : 0 < ‖(z i).1 - (z j).1‖ := lt_trans hNinv_pos hsep
    have h4pos : 0 < (N : ℝ) ^ 4 := pow_pos hNpos 4
    have h1 : ((N : ℝ) ^ 4)⁻¹ < ‖(z i).1 - (z j).1‖ := by
      rwa [← hNinv]
    have hinv : ‖(z i).1 - (z j).1‖⁻¹ < (N : ℝ) ^ 4 := by
      have := (inv_lt_inv₀ hxpos (inv_pos.mpr h4pos)).2 h1
      simpa [inv_inv] using this
    exact (trkH3_init0_g_le_inv φ hφ ha ((z i).1 - (z j).1)).trans hinv.le
  have hpot : (2 / (N : ℝ)) * (∑ i : Fin l, ∑ j : Fin l,
      if i < j then trkH3_g φ (trkH3_a N) ((z i).1 - (z j).1) else 0) ≤
      2 * (l : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
    have hsum : (∑ i : Fin l, ∑ j : Fin l,
        if i < j then trkH3_g φ (trkH3_a N) ((z i).1 - (z j).1) else 0) ≤
        (l : ℝ) ^ 2 * (N : ℝ) ^ 4 := by
      have hinner : ∀ i : Fin l, (∑ j : Fin l,
          if i < j then trkH3_g φ (trkH3_a N) ((z i).1 - (z j).1) else 0) ≤
          (l : ℝ) * (N : ℝ) ^ 4 := by
        intro i
        calc (∑ j : Fin l, if i < j then trkH3_g φ (trkH3_a N) ((z i).1 - (z j).1) else 0)
            ≤ ∑ _j : Fin l, (N : ℝ) ^ 4 := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hij : i < j
              · rw [if_pos hij]
                exact hpair i j hij
              · rw [if_neg hij]
                positivity
          _ = (l : ℝ) * (N : ℝ) ^ 4 := by
              simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      calc (∑ i : Fin l, ∑ j : Fin l,
            if i < j then trkH3_g φ (trkH3_a N) ((z i).1 - (z j).1) else 0)
          ≤ ∑ _i : Fin l, ((l : ℝ) * (N : ℝ) ^ 4) :=
            Finset.sum_le_sum fun i _ => hinner i
        _ = (l : ℝ) ^ 2 * (N : ℝ) ^ 4 := by
            simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    have hcoef : 0 ≤ 2 / (N : ℝ) := by positivity
    calc (2 / (N : ℝ)) * (∑ i : Fin l, ∑ j : Fin l,
          if i < j then trkH3_g φ (trkH3_a N) ((z i).1 - (z j).1) else 0)
        ≤ (2 / (N : ℝ)) * ((l : ℝ) ^ 2 * (N : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum hcoef
      _ = 2 * (l : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
          field_simp [hNpos.ne']
  unfold trkH3_Hk
  linarith

/-- On the stopped support the spatial weight `𝒲_l` is bounded by a constant
depending only on `N, m, q, l`. -/
lemma trkH3Fin_Wcal_le_on_support
    {m : ℝ} (hm : 3 < m) {N l q : ℕ} (hN : 2 ≤ N)
    (hq : 2 ≤ q) {z : Fin l → Phase} (hz : z ∈ trkH3Fin_support N m l) :
    trkH3_Wcal m q l z ≤
      ((1 + ((N : ℝ) ^ (trkH3_J m)) ^ 2) ^
        (m * ((q : ℝ) - 1) / 2)) ^ l := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hexp : 0 ≤ m * ((q : ℝ) - 1) / 2 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hm0 : 0 < m := by linarith
    nlinarith
  unfold trkH3_Wcal
  calc (∏ i : Fin l, (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2))
      ≤ ∏ _i : Fin l,
          (1 + ((N : ℝ) ^ (trkH3_J m)) ^ 2) ^ (m * ((q : ℝ) - 1) / 2) := by
        refine Finset.prod_le_prod₀
          (fun i _ => Real.rpow_nonneg (by positivity) _) (fun i _ => ?_)
        have hx : ‖(z i).1‖ ≤ (N : ℝ) ^ (trkH3_J m) := by
          have hmem := (hz.1 i).1
          exact mem_closedBall_zero_iff.mp hmem
        have hbase : 1 + ‖(z i).1‖ ^ 2 ≤ 1 + ((N : ℝ) ^ (trkH3_J m)) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hx 2
          linarith
        exact Real.rpow_le_rpow (by positivity) hbase hexp
    _ = ((1 + ((N : ℝ) ^ (trkH3_J m)) ^ 2) ^
          (m * ((q : ℝ) - 1) / 2)) ^ l := by
        simp [Finset.prod_const, Finset.card_fin]

end VPFPChaos.Tracking.H3Close
