module
public import RepulsiveChaos.Restart.Shell.Decompose
public import RepulsiveChaos.Restart.Shell.Lipschitz

@[expose] public section
namespace RepulsiveChaos
open Set Filter Topology MeasureTheory

/-- Generic piece bound: `G = h • H` with `h` smooth and vanishing off the annulus `r ≤ |x| ≤ 4r`,
and `H` with derivative bounds `K / r^k` on the annulus; then `G` is `C²` with `‖Dᵏ G‖ ≤ 2^k A K / r^k`. -/
theorem piece_smul_bounds {h : Pos → ℝ} {H : Pos → Pos} {r A K : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hh : ContDiff ℝ 2 h)
    (hhb : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ k h x‖ ≤ A / r^k)
    (hh0 : ∀ x : Pos, (‖x‖ < r ∨ 4*r < ‖x‖) → h x = 0)
    (hHc : ContDiffOn ℝ 2 H {x : Pos | x ≠ 0})
    (hHb : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 → r ≤ ‖x‖ → ‖x‖ ≤ 4*r →
      ‖iteratedFDeriv ℝ k H x‖ ≤ K / r^k) :
    ContDiff ℝ 2 (fun x => h x • H x) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ k (fun x => h x • H x) x‖ ≤ 2^k * A * K / r^k := by
  have hU : IsOpen {x : Pos | x ≠ 0} := isOpen_ne
  have hUd : UniqueDiffOn ℝ {x : Pos | x ≠ 0} := hU.uniqueDiffOn
  have hhU : ContDiffOn ℝ 2 h {x : Pos | x ≠ 0} := hh.contDiffOn
  have hzero : ∀ x : Pos, (‖x‖ < r ∨ 4*r < ‖x‖) → (fun x => h x • H x) =ᶠ[nhds x] (fun _ => (0 : Pos)) := by
    intro x hx
    have hopen : IsOpen {y : Pos | ‖y‖ < r ∨ 4*r < ‖y‖} :=
      (isOpen_lt continuous_norm continuous_const).union (isOpen_lt continuous_const continuous_norm)
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp only [hh0 y hy, zero_smul]
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hball : ∀ᶠ y in nhds (0:Pos), ‖y‖ < r := by
        have : Metric.ball (0:Pos) r ∈ nhds (0:Pos) := Metric.ball_mem_nhds _ hr
        filter_upwards [this] with y hy
        simpa [Metric.mem_ball, dist_zero_right] using hy
      have hev : (fun x => h x • H x) =ᶠ[nhds (0:Pos)] (fun _ => (0 : Pos)) := by
        filter_upwards [hball] with y hy
        simp only [hh0 y (Or.inl hy), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hmem : {y : Pos | y ≠ 0} ∈ nhds x := hU.mem_nhds hx0
      exact (ContDiffOn.smul hhU hHc).contDiffAt hmem
  · intro k hk x
    by_cases hx : ‖x‖ < r ∨ 4*r < ‖x‖
    · have hev := hzero x hx
      have hz : iteratedFDeriv ℝ k (fun x => h x • H x) x = iteratedFDeriv ℝ k (fun _ => (0 : Pos)) x :=
        (Filter.EventuallyEq.iteratedFDeriv ℝ hev k).self_of_nhds
      rw [hz]
      have h0 : iteratedFDeriv ℝ k (fun _ => (0 : Pos)) x = 0 := by
        simp
      rw [h0, norm_zero]
      positivity
    · push_neg at hx
      have hxr1 : r ≤ ‖x‖ := hx.1
      have hxr2 : ‖x‖ ≤ 4*r := hx.2
      have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hxr1)
      have hkN : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
      have hL := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (f := h) (g := H)
        (s := {x : Pos | x ≠ 0}) hhU hHc hUd hx0 hkN
      have eG : ∀ i : ℕ, iteratedFDerivWithin ℝ i (fun x => h x • H x) {x : Pos | x ≠ 0} x =
          iteratedFDeriv ℝ i (fun x => h x • H x) x := fun i => iteratedFDerivWithin_of_isOpen i hU hx0
      have eh : ∀ i : ℕ, iteratedFDerivWithin ℝ i h {x : Pos | x ≠ 0} x = iteratedFDeriv ℝ i h x :=
        fun i => iteratedFDerivWithin_of_isOpen i hU hx0
      have eH : ∀ i : ℕ, iteratedFDerivWithin ℝ i H {x : Pos | x ≠ 0} x = iteratedFDeriv ℝ i H x :=
        fun i => iteratedFDerivWithin_of_isOpen i hU hx0
      simp only [eG, eh, eH] at hL
      have hsplit : ∀ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A / r^i) * (K / r^(k-i))
          = (k.choose i : ℝ) * (A*K / r^k) := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have e : (A / r^i) * (K / r^(k-i)) = A*K / r^k := by
          rw [div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hik]
        rw [mul_assoc, e]
      calc ‖iteratedFDeriv ℝ k (fun x => h x • H x) x‖
          ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i h x‖ *
              ‖iteratedFDeriv ℝ (k - i) H x‖ := hL
        _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A / r^i) * (K / r^(k-i)) := by
            apply Finset.sum_le_sum
            intro i hi
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := hhb i (le_trans hik hk) x
            have h2 := hHb (k - i) (le_trans (Nat.sub_le k i) hk) x hx0 hxr1 hxr2
            apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hA (pow_nonneg hr.le _))
        _ = ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A*K / r^k) := Finset.sum_congr rfl hsplit
        _ = (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) * (A*K / r^k) := by rw [Finset.sum_mul]
        _ = 2^k * A * K / r^k := by
            have hc : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = 2^k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [hc]; ring

/-- Product of two real functions with derivative bounds `A / r^i` and `B / r^i`:
`‖Dᵏ(f g)‖ ≤ 2^k A B / r^k` for `k ≤ 2`. -/
theorem real_prod_bounds {f g : Pos → ℝ} {r A B : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfb : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ k f x‖ ≤ A / r^k)
    (hgb : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ k g x‖ ≤ B / r^k) :
    ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ k (fun x => f x * g x) x‖ ≤ 2^k * A * B / r^k := by
  intro k hk x
  have hkN : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := f) (g := g) hf hg x hkN
  have hsplit : ∀ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A / r^i) * (B / r^(k-i))
      = (k.choose i : ℝ) * (A*B / r^k) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : (A / r^i) * (B / r^(k-i)) = A*B / r^k := by
      rw [div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hik]
    rw [mul_assoc, e]
  calc ‖iteratedFDeriv ℝ k (fun x => f x * g x) x‖
      ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (k - i) g x‖ := hL
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A / r^i) * (B / r^(k-i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hfb i (le_trans hik hk) x
        have h2 := hgb (k - i) (le_trans (Nat.sub_le k i) hk) x
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hA (pow_nonneg hr.le _))
    _ = ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A*B / r^k) := Finset.sum_congr rfl hsplit
    _ = (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) * (A*B / r^k) := by rw [Finset.sum_mul]
    _ = 2^k * A * B / r^k := by
        have hc : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = 2^k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hc]; ring

/-- Derivative bounds of the dyadic difference `pcW` for `j ≥ 1`, with `r = 2^{j-1} ε`. -/
theorem pcW_facts {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {C : ℝ} (hC : 0 ≤ C)
    (hrad : ∀ ρ : ℝ, 0 < ρ → ContDiff ℝ 2 (fun x : Pos => χ (‖x‖/ρ)) ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ n (fun x : Pos => χ (‖x‖/ρ)) x‖ ≤ C/ρ^n)
    {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : 1 ≤ j) :
      ContDiff ℝ 2 (fun x : Pos => pcW χ ε j x) ∧
      (∀ k : ℕ, k ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ k (fun x : Pos => pcW χ ε j x) x‖
          ≤ 2*C / (2^(j-1)*ε)^k) ∧
      (∀ x : Pos, (‖x‖ < 2^(j-1)*ε ∨ 4*(2^(j-1)*ε) ≤ ‖x‖) → pcW χ ε j x = 0) ∧
      (∀ x : Pos, |pcW χ ε j x| ≤ 1) := by
  have hj0 : j ≠ 0 := by omega
  have hpc : (fun x : Pos => pcW χ ε j x) =
      fun x : Pos => χ (‖x‖ / (2^j * ε)) - χ (‖x‖ / (2^(j-1) * ε)) := by
    funext x
    simp only [pcW, pcCut, if_neg hj0]
  set r : ℝ := 2^(j-1)*ε with hr_def
  have hr : 0 < r := by positivity
  have h2r : (2:ℝ)^j * ε = 2 * r := by
    rw [hr_def, show (2:ℝ)^j * ε = (2 * 2^(j-1)) * ε by
      rw [← pow_succ']; congr 2; omega]
    ring
  have hρ1 := hrad (2^j*ε) (by positivity)
  have hρ2 := hrad r hr
  have hcontdiff : ContDiff ℝ 2 (fun x : Pos => pcW χ ε j x) := by
    rw [hpc]; exact hρ1.1.sub hρ2.1
  refine ⟨hcontdiff, ?_, ?_, ?_⟩
  · intro k hk x
    have hkN : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
    have hsub : (fun x : Pos => χ (‖x‖ / (2^j * ε)) - χ (‖x‖ / r))
        = (fun x : Pos => χ (‖x‖ / (2^j * ε))) - (fun x : Pos => χ (‖x‖ / r)) := rfl
    rw [hpc, hsub, iteratedFDeriv_sub_apply (hρ1.1.contDiffAt.of_le hkN) (hρ2.1.contDiffAt.of_le hkN)]
    have b1 := hρ1.2 k hk x
    have b2 := hρ2.2 k hk x
    have hρ1' : C / (2^j*ε)^k ≤ C / r^k := by
      rw [h2r]; gcongr; linarith
    calc ‖iteratedFDeriv ℝ k (fun x : Pos => χ (‖x‖ / (2^j * ε))) x -
          iteratedFDeriv ℝ k (fun x : Pos => χ (‖x‖ / r)) x‖
        ≤ ‖iteratedFDeriv ℝ k (fun x : Pos => χ (‖x‖ / (2^j * ε))) x‖ +
          ‖iteratedFDeriv ℝ k (fun x : Pos => χ (‖x‖ / r)) x‖ := norm_sub_le _ _
      _ ≤ C / (2^j*ε)^k + C / r^k := add_le_add b1 b2
      _ ≤ C / r^k + C / r^k := by linarith
      _ = 2*C / r^k := by ring
  · intro x hx
    simp only [pcW, pcCut, if_neg hj0]
    rcases hx with hx | hx
    · have h1 : ‖x‖ / (2^j*ε) ≤ 1 := by
        rw [div_le_one (by positivity)]; rw [h2r]; linarith
      have h2 : ‖x‖ / r ≤ 1 := by rw [div_le_one hr]; linarith
      rw [hχ.inner _ h1, hχ.inner _ h2, sub_self]
    · have h1 : 2 ≤ ‖x‖ / (2^j*ε) := by
        rw [le_div_iff₀ (by positivity), h2r]; linarith
      have h2 : 2 ≤ ‖x‖ / r := by
        rw [le_div_iff₀ hr]; linarith
      rw [hχ.outer _ h1, hχ.outer _ h2, sub_self]
  · intro x
    simp only [hpc]
    have a1 := hχ.range (‖x‖ / (2^j*ε))
    have a2 := hχ.range (‖x‖ / r)
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- Annulus estimate for real powers: `r ≤ s ≤ 4r`, `e ≤ 1` gives `s^e ≤ 4 r^e`. -/
theorem rpow_annulus_le {r s e : ℝ} (hr : 0 < r) (hs1 : r ≤ s) (hs2 : s ≤ 4*r) (he : e ≤ 1) :
    s^e ≤ 4 * r^e := by
  rcases le_total e 0 with h0 | h0
  · have := Real.rpow_le_rpow_of_nonpos hr hs1 h0
    have : (0:ℝ) ≤ 4 * r^e := by positivity
    linarith
  · have hs : 0 < s := lt_of_lt_of_le hr hs1
    have h1 : s^e ≤ (4*r)^e := Real.rpow_le_rpow hs.le hs2 h0
    rw [Real.mul_rpow (by norm_num) hr.le] at h1
    have h4 : (4:ℝ)^e ≤ 4 := by
      calc (4:ℝ)^e ≤ (4:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
        _ = 4 := Real.rpow_one 4
    have hre : 0 ≤ r^e := Real.rpow_nonneg hr.le e
    calc s^e ≤ 4^e * r^e := h1
      _ ≤ 4 * r^e := mul_le_mul_of_nonneg_right h4 hre

/-- The core force in the inner branch `‖x‖ < c` is `c^{σ-3} • unitInnerForce σ`. -/
theorem coreForce_inner_eq {c σ : ℝ} (hc : 0 < c) (x : Pos) (hxc : ‖x‖ < c) :
    coreForce c σ x = c^(σ-3:ℝ) • unitInnerForce σ x := by
  by_cases hx0 : x = 0
  · subst hx0; simp [coreForce, unitInnerForce]
  · rw [coreForce, if_neg hx0, if_neg (not_le.mpr hxc), unitInnerForce, smul_smul]
    congr 1
    have hn : (0:ℝ) ≤ ‖x‖ := norm_nonneg x
    rw [Real.div_rpow hn hc.le]
    have e : c^(σ-3:ℝ) = c^(-3:ℝ) / c^(-σ) := by
      rw [← Real.rpow_sub hc]; congr 1; ring
    rw [e]; ring

/-- The core force in the outer branch `c ≤ ‖x‖` is the Coulomb kernel `unitOuterForce`. -/
theorem coreForce_outer_eq {c σ : ℝ} (x : Pos) (hc : c ≤ ‖x‖) :
    coreForce c σ x = unitOuterForce x := by
  by_cases hx0 : x = 0
  · subst hx0; simp [coreForce, unitOuterForce]
  · rw [coreForce, if_neg hx0, if_pos hc]
    simp [CoulombCutoff.coulombKernel, unitOuterForce]

/-- Scaled inner branch: derivative bounds `4 C_F c^{-2} / r^k` on the annulus `r ≤ |x| ≤ 4r ≤ 4c`. -/
theorem H_in_facts {σ c r CF : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (hc : 0 < c) (hr : 0 < r) (hrc : r ≤ c)
    (hCF : 0 < CF)
    (hb : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ k (unitInnerForce σ) x‖ ≤ CF * ‖x‖^((1-σ) - (k:ℝ))) :
      ContDiffOn ℝ 2 (fun x : Pos => c^(σ-3:ℝ) • unitInnerForce σ x) {x : Pos | x ≠ 0} ∧
      (∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 → r ≤ ‖x‖ → ‖x‖ ≤ 4*r →
        ‖iteratedFDeriv ℝ k (fun x : Pos => c^(σ-3:ℝ) • unitInnerForce σ x) x‖
          ≤ 4 * CF * c^(-2:ℝ) / r^k) ∧
      (∀ x : Pos, ‖x‖ ≤ c → ‖c^(σ-3:ℝ) • unitInnerForce σ x‖ ≤ CF * c^(-2:ℝ)) := by
  refine ⟨(unitInner_contDiffOn σ).const_smul _, ?_, ?_⟩
  · intro k hk x hx hxr1 hxr2
    have hkN : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
    have hcA : ContDiffAt ℝ (k : WithTop ℕ∞) (unitInnerForce σ) x :=
      ((unitInner_contDiffOn σ).contDiffAt (isOpen_ne.mem_nhds hx)).of_le hkN
    have hsm : iteratedFDeriv ℝ k (fun x : Pos => c^(σ-3:ℝ) • unitInnerForce σ x) x
        = c^(σ-3:ℝ) • iteratedFDeriv ℝ k (unitInnerForce σ) x :=
      iteratedFDeriv_const_smul_apply (a := c^(σ-3:ℝ)) hcA
    rw [hsm, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
    have hF := hb k hk x hx
    have hann := rpow_annulus_le (e := (1-σ) - (k:ℝ)) hr hxr1 hxr2 (by
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith)
    have hrk : r^((1-σ) - (k:ℝ)) = r^(1-σ) / r^k := by
      rw [Real.rpow_sub hr, Real.rpow_natCast]
    have hκ : 0 ≤ c^(σ-3:ℝ) := Real.rpow_nonneg hc.le _
    have hc2 : c^(-2:ℝ) = c^(σ-3:ℝ) * c^(1-σ) := by
      rw [← Real.rpow_add hc]; congr 1; ring
    have hkc : c^(σ-3:ℝ) * r^(1-σ) ≤ c^(-2:ℝ) := by
      rw [hc2]
      apply mul_le_mul_of_nonneg_left _ hκ
      exact Real.rpow_le_rpow hr.le hrc (by linarith)
    have hrk_pos : 0 < r^k := pow_pos hr k
    calc c^(σ-3:ℝ) * ‖iteratedFDeriv ℝ k (unitInnerForce σ) x‖
        ≤ c^(σ-3:ℝ) * (CF * ‖x‖^((1-σ) - (k:ℝ))) := mul_le_mul_of_nonneg_left hF hκ
      _ ≤ c^(σ-3:ℝ) * (CF * (4 * r^((1-σ) - (k:ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hann hCF.le) hκ
      _ = 4 * CF * (c^(σ-3:ℝ) * r^(1-σ)) / r^k := by rw [hrk]; ring
      _ ≤ 4 * CF * c^(-2:ℝ) / r^k := by
          apply div_le_div_of_nonneg_right _ hrk_pos.le
          exact mul_le_mul_of_nonneg_left hkc (by positivity)
  · intro x hxc
    by_cases hx0 : x = 0
    · subst hx0
      have h00 : unitInnerForce σ 0 = 0 := by simp [unitInnerForce]
      rw [h00, smul_zero, norm_zero]
      exact mul_nonneg hCF.le (Real.rpow_nonneg hc.le _)
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
      have hF := hb 0 (by norm_num) x hx0
      simp only [norm_iteratedFDeriv_zero, CharP.cast_eq_zero, sub_zero] at hF
      have hκ : 0 ≤ c^(σ-3:ℝ) := Real.rpow_nonneg hc.le _
      have hc2 : c^(-2:ℝ) = c^(σ-3:ℝ) * c^(1-σ) := by
        rw [← Real.rpow_add hc]; congr 1; ring
      have hpow : ‖x‖^(1-σ) ≤ c^(1-σ) := Real.rpow_le_rpow hn.le hxc (by linarith)
      calc c^(σ-3:ℝ) * ‖unitInnerForce σ x‖ ≤ c^(σ-3:ℝ) * (CF * ‖x‖^(1-σ)) :=
            mul_le_mul_of_nonneg_left hF hκ
        _ ≤ c^(σ-3:ℝ) * (CF * c^(1-σ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hCF.le) hκ
        _ = CF * c^(-2:ℝ) := by rw [hc2]; ring

end RepulsiveChaos
