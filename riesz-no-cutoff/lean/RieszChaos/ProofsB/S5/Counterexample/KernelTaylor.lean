module

public import RieszChaos.ProofsB.KernelGeometry

/-!
# First- and second-order estimates for the Riesz kernel away from the origin

For `1 ≤ α`, the Riesz kernel `K(x) = |x|^{-(1+α)} x` satisfies:
* a Lipschitz bound for `DK` on small displacements;
* the corresponding second-order Taylor estimate for `K`.

Both are proved from the explicit formula for `DK` in `KernelGeometry`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal

namespace S5Counterexample

open RieszChaos RieszChaos.ProofsB RieszChaos.Geometry

/-- Elementary Lipschitz bound for `u ↦ u^{-q}` on a positive interval. -/
lemma abs_rpow_neg_sub_le_of_min {q : ℝ} (hq : 0 < q) {s t r m : ℝ}
    (_hs : 0 < s) (_ht : 0 < t) (hm : 0 < m) (hms : m ≤ s) (hmt : m ≤ t)
    (hd : |t - s| ≤ r) :
    |t ^ (-q) - s ^ (-q)| ≤ q * m ^ (-q - 1) * r := by
  have hconv : Convex ℝ (Set.uIcc s t) := convex_uIcc s t
  have hderiv : ∀ u ∈ Set.uIcc s t,
      HasDerivWithinAt (fun u : ℝ => u ^ (-q)) ((-q) * u ^ (-q - 1)) (Set.uIcc s t) u := by
    intro u hu
    have hu0 : u ≠ 0 := by
      have hum : m ≤ u := by
        rcases (Set.mem_uIcc.mp hu) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith
      exact (lt_of_lt_of_le hm hum).ne'
    have h := Real.hasDerivAt_rpow_const (x := u) (p := -q) (Or.inl hu0)
    simpa using h.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.uIcc s t, ‖(-q) * u ^ (-q - 1)‖ ≤ q * m ^ (-q - 1) := by
    intro u hu
    have hum : m ≤ u := by
      rcases (Set.mem_uIcc.mp hu) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith
    have hu0 : 0 < u := lt_of_lt_of_le hm hum
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hq,
      abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm hum (by linarith : -q - 1 ≤ 0)) hq.le
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => hderiv u hu) (fun u hu => hbound u hu) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have h2 : ‖t ^ (-q) - s ^ (-q)‖ ≤ q * m ^ (-q - 1) * |t - s| := by
    simpa [Real.norm_eq_abs, mul_assoc] using h
  exact h2.trans (mul_le_mul_of_nonneg_left hd (by positivity))

/-- Lipschitz bound for `DK` on displacements of size at most one third of
the distance to the origin. -/
lemma exists_norm_fderiv_rieszKernel_sub_le (α : ℝ) (hα : 1 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a w : Pos}, a ≠ 0 → ‖w‖ ≤ ‖a‖ / 3 →
      ‖fderiv ℝ (rieszKernel α) (a + w) - fderiv ℝ (rieszKernel α) a‖ ≤
        C * ‖a‖ ^ (-(α + 2)) * ‖w‖ := by
  let p : ℝ := 1 + α
  let q2 : ℝ := 1 + α + 2
  let C : ℝ := p * q2 * 16 * (3 / 2 : ℝ) ^ (α + 2)
  refine ⟨C, ?_, fun {a w} ha hh => ?_⟩
  · dsimp [C]
    positivity
  · set s := ‖a‖
    set r := ‖w‖
    have hs : 0 < s := norm_pos_iff.mpr ha
    set b := a + w
    set t := ‖b‖
    have htri : |t - s| ≤ r := by
      have habs := abs_norm_sub_norm_le b a
      have hba : b - a = w := by simp [b]
      rw [hba] at habs
      simpa [s, t, r] using habs
    have hsb : s ≤ t + r := by
      have hbh : b - w = a := by simp [b]
      calc s = ‖b - w‖ := by rw [hbh]
        _ ≤ t + r := norm_sub_le b w
    have ht_ge : 2 * s / 3 ≤ t := by linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity : 0 < 2 * s / 3) ht_ge
    have hb : b ≠ 0 := norm_pos_iff.mp ht_pos
    have ht_le : t ≤ 4 * s / 3 := by
      have hle := norm_add_le a w
      simp only [s, t, b] at hle ⊢
      linarith
    have hp : 0 < p := by dsimp [p]; linarith
    have hq2 : 0 < q2 := by dsimp [q2]; linarith
    have hm_pos : 0 < 2 * s / 3 := by positivity
    have hm_le_s : 2 * s / 3 ≤ s := by linarith
    have hm_le_t : 2 * s / 3 ≤ t := ht_ge
    have ht_2m : t ≤ 2 * (2 * s / 3) := by linarith
    -- rpow algebra helpers
    have hm_pow (q : ℝ) : (2 * s / 3) ^ (-q) = (3 / 2 : ℝ) ^ q * s ^ (-q) := by
      have hmul : 2 * s / 3 = (2 / 3) * s := by ring
      rw [hmul, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) hs.le]
      have hc : (2 / 3 : ℝ) ^ (-q) = (3 / 2 : ℝ) ^ q := by
        rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num,
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2), inv_inv]
      rw [hc]
    have hSpow : s ^ (-(1 + α) - 2) * s = s ^ (-(α + 2)) := by
      calc s ^ (-(1 + α) - 2) * s =
            s ^ (-(1 + α) - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ (-(1 + α) - 2 + 1) := (Real.rpow_add hs _ _).symm
        _ = s ^ (-(α + 2)) := by congr 1; ring
    have hm_shift : (2 * s / 3) ^ (-q2 - 1) * ((2 * s / 3) ^ 2) =
        (2 * s / 3) ^ (-(α + 2)) := by
      have h2r : (2 * s / 3) ^ (2 : ℝ) = (2 * s / 3) ^ 2 := by
        norm_num [Real.rpow_natCast]
      have h1 : (2 * s / 3) ^ (-q2 - 1) * (2 * s / 3) ^ (2 : ℝ) =
          (2 * s / 3) ^ (-q2 - 1 + 2) := (Real.rpow_add hm_pos _ _).symm
      rw [← h2r]
      rw [h1]
      congr 1
      dsimp [q2]
      ring
    have hCt : ∀ v : Pos,
        ‖(fderiv ℝ (rieszKernel α) b - fderiv ℝ (rieszKernel α) a) v‖ ≤
          C * s ^ (-(α + 2)) * r * ‖v‖ := by
      intro v
      set ib : ℝ := inner ℝ b v
      set ia : ℝ := inner ℝ a v
      set iw : ℝ := inner ℝ w v
      have hsc1 : |t ^ (-p) - s ^ (-p)| ≤
          p * (2 * s / 3) ^ (-p - 1) * r := by
        have hq1 : 0 < p := hp
        exact abs_rpow_neg_sub_le_of_min hq1 hs ht_pos hm_pos hm_le_s hm_le_t htri
      have hsc2 : |t ^ (-q2) - s ^ (-q2)| ≤
          q2 * (2 * s / 3) ^ (-q2 - 1) * r :=
        abs_rpow_neg_sub_le_of_min hq2 hs ht_pos hm_pos hm_le_s hm_le_t htri
      have hpow_eq2 : ∀ u : ℝ, u ^ (-(1 + α) - 2) = u ^ (-q2) := by
        intro u
        congr 1
        dsimp [q2]
        ring
      have hpeq : ∀ u : ℝ, u ^ (-(1 + α)) = u ^ (-p) := by
        intro u
        rfl
      have hbmul : ‖(t ^ (-(1 + α)) - s ^ (-(1 + α))) • v‖ ≤
          p * (2 * s / 3) ^ (-p - 1) * r * ‖v‖ := by
        rw [hpeq, hpeq]
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hsc1 (norm_nonneg v)
      have hbase : (fderiv ℝ (rieszKernel α) b - fderiv ℝ (rieszKernel α) a) v =
          (t ^ (-(1 + α)) - s ^ (-(1 + α))) • v +
            (-(1 + α)) • ((t ^ (-(1 + α) - 2) * ib) • b -
              (s ^ (-(1 + α) - 2) * ia) • a) := by
        change (fderiv ℝ (rieszKernel α) b) v - (fderiv ℝ (rieszKernel α) a) v = _
        rw [apply_fderiv_rieszKernel (α := α) hb v, apply_fderiv_rieszKernel (α := α) ha v]
        dsimp [ib, ia]
        module
      have hib_bd : |ib| ≤ t * ‖v‖ := by
        simpa [ib, t] using abs_real_inner_le_norm b v
      have hia_bd : |ia| ≤ s * ‖v‖ := by
        simpa [ia, s] using abs_real_inner_le_norm a v
      have hiw_bd : |iw| ≤ r * ‖v‖ := by
        simpa [iw, r] using abs_real_inner_le_norm w v
      have hWsplit : ib • b - ia • a = iw • b + ia • w := by
        have hb_eq : b = a + w := rfl
        have hib_eq : ib = ia + iw := by
          dsimp [ib, ia, iw]
          rw [hb_eq, inner_add_left]
        calc ib • b - ia • a = (ia + iw) • b - ia • a := by rw [hib_eq]
          _ = iw • b + ia • (b - a) := by module
          _ = iw • b + ia • w := by rw [show b - a = w by simp [b]]
      have hW2_bd : ‖ib • b - ia • a‖ ≤ (t + s) * r * ‖v‖ := by
        rw [hWsplit]
        calc ‖iw • b + ia • w‖
            ≤ ‖iw • b‖ + ‖ia • w‖ := norm_add_le _ _
          _ = |iw| * t + |ia| * r := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ (r * ‖v‖) * t + (s * ‖v‖) * r := by
              gcongr
          _ = (t + s) * r * ‖v‖ := by ring
      have hTsplit : (t ^ (-(1 + α) - 2) * ib) • b -
            (s ^ (-(1 + α) - 2) * ia) • a =
          (((t ^ (-(1 + α) - 2) - s ^ (-(1 + α) - 2)) * ib) • b) +
            s ^ (-(1 + α) - 2) • (ib • b - ia • a) := by
        module
      have hT1_bd : ‖((t ^ (-(1 + α) - 2) - s ^ (-(1 + α) - 2)) * ib) • b‖ ≤
          (q2 * (2 * s / 3) ^ (-q2 - 1) * r) * (t * ‖v‖) * t := by
        rw [norm_smul]
        have hscalar : ‖((t ^ (-(1 + α) - 2) - s ^ (-(1 + α) - 2)) * ib)‖ =
            |t ^ (-(1 + α) - 2) - s ^ (-(1 + α) - 2)| * |ib| := by
          rw [Real.norm_eq_abs, abs_mul]
        rw [hscalar, (show ‖b‖ = t from rfl)]
        have h1 : |t ^ (-(1 + α) - 2) - s ^ (-(1 + α) - 2)| =
            |t ^ (-q2) - s ^ (-q2)| := by rw [hpow_eq2, hpow_eq2]
        rw [h1]
        calc |t ^ (-q2) - s ^ (-q2)| * |ib| * t
            ≤ |t ^ (-q2) - s ^ (-q2)| * (t * ‖v‖) * t := by
              gcongr
          _ ≤ (q2 * (2 * s / 3) ^ (-q2 - 1) * r) * (t * ‖v‖) * t := by
              gcongr
      have hTnorm : ‖(t ^ (-(1 + α) - 2) * ib) • b -
            (s ^ (-(1 + α) - 2) * ia) • a‖ ≤
          (q2 * (2 * s / 3) ^ (-q2 - 1) * r) * (t * ‖v‖) * t +
            s ^ (-(1 + α) - 2) * ((t + s) * r * ‖v‖) := by
        rw [hTsplit]
        refine (norm_add_le _ _).trans ?_
        have hSnonneg : 0 ≤ s ^ (-(1 + α) - 2) := Real.rpow_nonneg hs.le _
        have h2 : ‖s ^ (-(1 + α) - 2) • (ib • b - ia • a)‖ =
            s ^ (-(1 + α) - 2) * ‖ib • b - ia • a‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hSnonneg]
        rw [h2]
        exact add_le_add hT1_bd (mul_le_mul_of_nonneg_left hW2_bd hSnonneg)
      have hdiff_bd :
          ‖(fderiv ℝ (rieszKernel α) b - fderiv ℝ (rieszKernel α) a) v‖ ≤
            p * (2 * s / 3) ^ (-p - 1) * r * ‖v‖ +
              p * ((q2 * (2 * s / 3) ^ (-q2 - 1) * r) * (t * ‖v‖) * t +
                s ^ (-(1 + α) - 2) * ((t + s) * r * ‖v‖)) := by
        rw [hbase]
        refine (norm_add_le _ _).trans ?_
        have hp0 : 0 ≤ p := hp.le
        have hnorm_p : ‖((-(1 + α)) • ((t ^ (-(1 + α) - 2) * ib) • b -
              (s ^ (-(1 + α) - 2) * ia) • a))‖ =
            p * ‖(t ^ (-(1 + α) - 2) * ib) • b -
              (s ^ (-(1 + α) - 2) * ia) • a‖ := by
          have hαp : -(1 + α) = -p := by rfl
          rw [norm_smul, Real.norm_eq_abs, hαp, abs_neg, abs_of_pos hp]
        rw [hnorm_p]
        exact add_le_add hbmul (mul_le_mul_of_nonneg_left hTnorm hp0)
      -- bound the scalar powers
      have hm_pow_shift : ∀ q : ℝ, (2 * s / 3) ^ (-q) =
          (3 / 2 : ℝ) ^ q * s ^ (-q) := hm_pow
      have hbase_ge : 1 ≤ (3 / 2 : ℝ) ^ (α + 2) := by
        exact Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2) (by linarith)
      have hq2ge : 4 ≤ q2 := by dsimp [q2]; linarith
      have hfirst : p * (2 * s / 3) ^ (-p - 1) * r * ‖v‖ ≤
          p * ((3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2))) * r * ‖v‖ := by
        have hpow : (2 * s / 3) ^ (-p - 1) =
            (3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2)) := by
          rw [show -p - 1 = -(p + 1) by ring]
          rw [hm_pow (p + 1)]
          have hp1 : p + 1 = α + 2 := by dsimp [p]; ring
          rw [hp1]
        rw [hpow]
      have hterm1 : (q2 * (2 * s / 3) ^ (-q2 - 1) * r) * (t * ‖v‖) * t ≤
          4 * q2 * ((3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2))) * r * ‖v‖ := by
        have ht_sq : t ^ 2 ≤ 4 * (2 * s / 3) ^ 2 := by
          have hnn : 0 ≤ t := norm_nonneg b
          nlinarith
        have hm_neg : (2 * s / 3) ^ (-q2 - 1) * t ^ 2 ≤
            4 * ((2 * s / 3) ^ (-(α + 2))) := by
          calc (2 * s / 3) ^ (-q2 - 1) * t ^ 2
              ≤ (2 * s / 3) ^ (-q2 - 1) * (4 * (2 * s / 3) ^ 2) := by
                exact mul_le_mul_of_nonneg_left ht_sq (Real.rpow_nonneg hm_pos.le _)
            _ = 4 * ((2 * s / 3) ^ (-q2 - 1) * (2 * s / 3) ^ 2) := by ring
            _ = 4 * ((2 * s / 3) ^ (-(α + 2))) := by rw [hm_shift]
        have hm_eq : (2 * s / 3) ^ (-(α + 2)) =
            (3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2)) := hm_pow (α + 2)
        have hcenter : (2 * s / 3) ^ (-q2 - 1) * t ^ 2 ≤
            4 * ((3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2))) := by
          rw [← hm_eq]
          exact hm_neg
        calc (q2 * (2 * s / 3) ^ (-q2 - 1) * r) * (t * ‖v‖) * t
            = q2 * r * ‖v‖ * ((2 * s / 3) ^ (-q2 - 1) * t ^ 2) := by ring
          _ ≤ q2 * r * ‖v‖ * (4 * ((3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2)))) := by
              gcongr
          _ = 4 * q2 * ((3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2))) * r * ‖v‖ := by ring
      have hterm2 : s ^ (-(1 + α) - 2) * ((t + s) * r * ‖v‖) ≤
          (7 / 3) * s ^ (-(α + 2)) * r * ‖v‖ := by
        have hts : t + s ≤ 7 * s / 3 := by linarith
        calc s ^ (-(1 + α) - 2) * ((t + s) * r * ‖v‖)
            ≤ s ^ (-(1 + α) - 2) * ((7 * s / 3) * r * ‖v‖) := by
              gcongr
          _ = (7 / 3) * (s ^ (-(1 + α) - 2) * s) * r * ‖v‖ := by ring
          _ = (7 / 3) * s ^ (-(α + 2)) * r * ‖v‖ := by rw [hSpow]
      have hsecond : p * ((q2 * (2 * s / 3) ^ (-q2 - 1) * r) * (t * ‖v‖) * t +
            s ^ (-(1 + α) - 2) * ((t + s) * r * ‖v‖)) ≤
          p * ((4 * q2 * ((3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2))) +
            (7 / 3) * s ^ (-(α + 2))) * r * ‖v‖) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        calc (q2 * (2 * s / 3) ^ (-q2 - 1) * r) * (t * ‖v‖) * t +
              s ^ (-(1 + α) - 2) * ((t + s) * r * ‖v‖)
            ≤ 4 * q2 * ((3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2))) * r * ‖v‖ +
                (7 / 3) * s ^ (-(α + 2)) * r * ‖v‖ := add_le_add hterm1 hterm2
          _ = _ := by ring
      have hKleC : p * ((3 / 2 : ℝ) ^ (α + 2) +
            4 * q2 * ((3 / 2 : ℝ) ^ (α + 2)) + 7 / 3) ≤ C := by
        dsimp [C]
        have hb1 : 1 ≤ (3 / 2 : ℝ) ^ (α + 2) := hbase_ge
        have hq47 : (7 / 3 : ℝ) ≤ 12 * q2 - 1 := by linarith
        have hprod : (7 / 3 : ℝ) ≤ (12 * q2 - 1) * ((3 / 2 : ℝ) ^ (α + 2)) := by
          calc (7 / 3 : ℝ) = (7 / 3) * 1 := by ring
            _ ≤ (12 * q2 - 1) * ((3 / 2 : ℝ) ^ (α + 2)) :=
                mul_le_mul hq47 hb1 (by norm_num) (by linarith)
        have hdiff : 0 ≤ p * q2 * 16 * (3 / 2 : ℝ) ^ (α + 2) -
            p * ((3 / 2 : ℝ) ^ (α + 2) + 4 * q2 * (3 / 2 : ℝ) ^ (α + 2) + 7 / 3) := by
          have heq : p * q2 * 16 * (3 / 2 : ℝ) ^ (α + 2) -
              p * ((3 / 2 : ℝ) ^ (α + 2) + 4 * q2 * (3 / 2 : ℝ) ^ (α + 2) + 7 / 3) =
              p * ((12 * q2 - 1) * (3 / 2 : ℝ) ^ (α + 2) - 7 / 3) := by ring
          rw [heq]
          exact mul_nonneg hp.le (by linarith)
        linarith
      calc ‖(fderiv ℝ (rieszKernel α) b - fderiv ℝ (rieszKernel α) a) v‖
          ≤ p * (2 * s / 3) ^ (-p - 1) * r * ‖v‖ +
              p * ((q2 * (2 * s / 3) ^ (-q2 - 1) * r) * (t * ‖v‖) * t +
                s ^ (-(1 + α) - 2) * ((t + s) * r * ‖v‖)) := hdiff_bd
        _ ≤ p * ((3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2))) * r * ‖v‖ +
              p * ((4 * q2 * ((3 / 2 : ℝ) ^ (α + 2) * s ^ (-(α + 2))) +
                (7 / 3) * s ^ (-(α + 2))) * r * ‖v‖) := add_le_add hfirst hsecond
        _ = p * ((3 / 2 : ℝ) ^ (α + 2) +
              4 * q2 * ((3 / 2 : ℝ) ^ (α + 2)) + 7 / 3) *
              s ^ (-(α + 2)) * r * ‖v‖ := by ring
        _ ≤ C * s ^ (-(α + 2)) * r * ‖v‖ := by
            gcongr
    refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun v => hCt v
    · dsimp [C]
      positivity


/-- Second-order Taylor estimate for the Riesz kernel on displacements of
size at most one third of the distance to the origin. -/
lemma exists_norm_rieszKernel_taylor_le (α : ℝ) (hα : 1 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a w : Pos}, a ≠ 0 → ‖w‖ ≤ ‖a‖ / 3 →
      ‖rieszKernel α (a + w) - rieszKernel α a - fderiv ℝ (rieszKernel α) a w‖ ≤
        C * ‖a‖ ^ (-(α + 2)) * ‖w‖ ^ 2 := by
  obtain ⟨C, hC0, hClip⟩ := exists_norm_fderiv_rieszKernel_sub_le α hα
  refine ⟨C, hC0, fun {a w} ha hh => ?_⟩
  set s := ‖a‖
  set r := ‖w‖
  have hs : 0 < s := norm_pos_iff.mpr ha
  have hr0 : 0 ≤ r := norm_nonneg w
  have hhr : r ≤ s / 3 := hh
  let L : Pos →L[ℝ] Pos := fderiv ℝ (rieszKernel α) a
  let F : Pos → Pos := fun x => rieszKernel α x - L x
  let F' : Pos → Pos →L[ℝ] Pos := fun x => fderiv ℝ (rieszKernel α) x - L
  let S : Set Pos := Metric.closedBall a r
  have hconv : Convex ℝ S := convex_closedBall a r
  have hS_sub : ∀ x ∈ S, x ≠ 0 := by
    intro x hx hx0
    have hdist : ‖x - a‖ ≤ r := by
      simpa [S, Metric.mem_closedBall, dist_eq_norm] using hx
    have hsa : ‖a - x‖ ≤ r := by simpa [norm_sub_rev] using hdist
    have hx_eq : a - x = a := by simp [hx0]
    have ha_eq : ‖a - x‖ = s := by rw [hx_eq]
    have hle := norm_sub_le a x
    rw [ha_eq] at hsa
    linarith
  have hderiv : ∀ x ∈ S, HasFDerivWithinAt F (F' x) S x := by
    intro x hx
    have hx0 : x ≠ 0 := hS_sub x hx
    have hKraw := hasFDerivAt_rieszKernel (α := α) hx0
    have hK : HasFDerivAt (rieszKernel α) (fderiv ℝ (rieszKernel α) x) x := by
      rw [hKraw.fderiv]
      exact hKraw
    have hL : HasFDerivAt (fun y : Pos => L y) L x :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) L (x := x)
    have h := hK.sub hL
    change HasFDerivAt (fun y : Pos => rieszKernel α y - L y) _ x at h
    exact h.hasFDerivWithinAt
  have hbound : ∀ x ∈ S, ‖F' x‖ ≤ C * s ^ (-(α + 2)) * r := by
    intro x hx
    have hdist : ‖x - a‖ ≤ r := by
      simpa [S, Metric.mem_closedBall, dist_eq_norm] using hx
    have hx0 : x ≠ 0 := hS_sub x hx
    have hdist3 : ‖x - a‖ ≤ ‖a‖ / 3 := by
      have hsa : ‖a‖ = s := rfl
      rw [hsa]
      exact hdist.trans hhr
    have hstep := hClip (a := a) (w := x - a) ha hdist3
    have hxeq : a + (x - a) = x := by abel
    rw [hxeq] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left hdist
      (mul_nonneg hC0 (Real.rpow_nonneg hs.le _)))
  have ha_mem : a ∈ S := by
    simp [S, Metric.mem_closedBall, dist_eq_norm, r]
  have haw_mem : a + w ∈ S := by
    have hsub : a + w - a = w := by abel
    simp [S, Metric.mem_closedBall, dist_eq_norm, r, hsub]
  have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := F) (f' := F') (C := C * s ^ (-(α + 2)) * r)
    hderiv hbound ha_mem haw_mem
  have hdiff : F (a + w) - F a =
      rieszKernel α (a + w) - rieszKernel α a - fderiv ℝ (rieszKernel α) a w := by
    dsimp [F, L]
    rw [map_add]
    abel
  rw [hdiff] at hmvt
  have hnorm_eq : ‖(a + w) - a‖ = r := by
    have : a + w - a = w := by abel
    rw [this]
  rw [hnorm_eq] at hmvt
  calc ‖rieszKernel α (a + w) - rieszKernel α a - fderiv ℝ (rieszKernel α) a w‖
      ≤ (C * s ^ (-(α + 2)) * r) * r := hmvt
    _ = C * s ^ (-(α + 2)) * r ^ 2 := by ring
    _ = C * s ^ (-(α + 2)) * ‖w‖ ^ 2 := by rw [show r = ‖w‖ from rfl]
end S5Counterexample
