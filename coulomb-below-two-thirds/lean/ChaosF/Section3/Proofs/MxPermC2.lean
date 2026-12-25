module

public import ChaosF.Section3.Proofs.MxPermC1
public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxSum
public import ChaosF.Section3.Proofs.MxIntA
public import ChaosF.Section3.Proofs.MxG1C2

/-! # Part F, Section 3: the permanent velocity test, the jump terms and the open analytic items (FILE MxPermC2, prefix `mxc_`)

* `mxc_jump_sum` (closed): the jump terms of `Work.SignedUnif` for the family of all sources with end time `T`
  are at most `k² s² Cg`, where `Cg` bounds `Hg` on the box at the end time.
* `mxc_Hg_bound` (item (a), open): the box bound `‖Hg‖ + U‖D³ g‖ ≤ C L^p s²/W³`.
* `mxc_DHg_bound` (item (b), open): the pair sum of `s² μ ‖DHg‖` is at most `C L^p (k s²/W²)(Qs + Zz)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

theorem mxc_norm_nn {G : Type*} [NormedAddCommGroup G] (a : G) : 0 ≤ ‖a‖ := norm_nonneg a

theorem mxc_norm_zero {G : Type*} [NormedAddCommGroup G] : ‖(0 : G)‖ = 0 := norm_zero

/-- Jump terms of `Work.SignedUnif` for the family of all sources with end time `T`. -/
theorem mxc_jump_sum {T : ℝ} {S : Finset (Fin N)} {J₀ : Finset ℝ} {X V X' V' : Fin N → ℝ → Pos}
    (hs : mx_Src T S J₀ X V X' V') (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hX0 : ∀ j, ∀ u, u ≤ 0 → X j u = X j 0) (hV0 : ∀ j, ∀ u, u ≤ 0 → V j u = V j 0)
    (hT : 0 < T) (J' : Finset ℝ) (hJ' : ∀ τ ∈ J', τ ∈ Icc 0 T)
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (ε s2 Cg k0 : ℝ)
    (hε : 0 ≤ ε) (hs2 : 0 ≤ s2) (hCg : 0 ≤ Cg) (hcard : ((Sparse.members A entry T).card : ℝ) ≤ k0)
    (hbd : ∀ l ∈ Sparse.members A entry T, ∀ u ∈ Ioo 0 T,
      ‖Work.Hg (mx_fam S k (fun _ => T) X V) u (γ T l).1 (γ T l).2‖ ≤ Cg) :
    ∑ τ ∈ J', ∑ i ∈ Sparse.members A entry τ,
        ∑ l ∈ (Sparse.members A entry τ).filter (fun l => i < l),
          s2 * Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / ε) * ‖Work.jump (mx_fam S k (fun _ => T) X V) τ (γ τ l).1 (γ τ l).2‖
      ≤ k0 ^ 2 * s2 * Cg := by
  have hmu : ∀ r : ℝ, 0 ≤ r → Sparse.mu r ≤ 1 := fun r hr => by
    unfold Sparse.mu
    exact inv_le_one_of_one_le₀ (by linarith)
  have key : ∀ τ ∈ J', τ ≠ T → ∑ i ∈ Sparse.members A entry τ,
      ∑ l ∈ (Sparse.members A entry τ).filter (fun l => i < l),
        s2 * Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / ε) *
          ‖Work.jump (mx_fam S k (fun _ => T) X V) τ (γ τ l).1 (γ τ l).2‖ = 0 := by
    intro τ hτ hne
    have hj : ∀ x v : Pos, Work.jump (mx_fam S k (fun _ => T) X V) τ x v = 0 := by
      intro x v
      rcases (hJ' τ hτ).1.eq_or_lt with h | h
      · subst h
        exact mxc_jump_zero hs k hk hX0 hV0 hT x v
      · exact mxc_jump_mid hs k hk ⟨h, lt_of_le_of_ne (hJ' τ hτ).2 hne⟩ hne x v
    have hn0 : ∀ x v : Pos, ‖Work.jump (mx_fam S k (fun _ => T) X V) τ x v‖ = 0 := fun x v => by
      rw [hj x v]; exact mxc_norm_zero (G := Pos →L[ℝ] Pos →L[ℝ] ℝ)
    simp [hn0]
  by_cases hTJ : T ∈ J'
  · rw [Finset.sum_eq_single_of_mem T hTJ (fun τ hτ hne => key τ hτ hne)]
    set B := Sparse.members A entry T with hB
    -- each summand at the final time is at most `s2 * Cg`
    have hterm : ∀ i ∈ B, ∀ l ∈ B.filter (fun l => i < l),
        s2 * Sparse.mu (‖(γ T i).1 - (γ T l).1‖ / ε) *
          ‖Work.jump (mx_fam S k (fun _ => T) X V) T (γ T l).1 (γ T l).2‖ ≤ s2 * Cg := by
      intro i _ l hl
      have hlm : l ∈ B := (Finset.mem_filter.1 hl).1
      have hr : 0 ≤ ‖(γ T i).1 - (γ T l).1‖ / ε := div_nonneg (norm_nonneg _) hε
      have hj : ‖Work.jump (mx_fam S k (fun _ => T) X V) T (γ T l).1 (γ T l).2‖ ≤ Cg :=
        mxc_jump_end hs k hk hT _ _ (hbd l hlm)
      have h1 : Sparse.mu (‖(γ T i).1 - (γ T l).1‖ / ε) * ‖Work.jump (mx_fam S k (fun _ => T) X V) T (γ T l).1 (γ T l).2‖ ≤ Cg :=
        (mul_le_mul (hmu _ hr) hj (mxc_norm_nn (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) _) zero_le_one).trans_eq (one_mul _)
      calc s2 * Sparse.mu (‖(γ T i).1 - (γ T l).1‖ / ε) *
            ‖Work.jump (mx_fam S k (fun _ => T) X V) T (γ T l).1 (γ T l).2‖
          = s2 * (Sparse.mu (‖(γ T i).1 - (γ T l).1‖ / ε) *
            ‖Work.jump (mx_fam S k (fun _ => T) X V) T (γ T l).1 (γ T l).2‖) := mul_assoc _ _ _
        _ ≤ s2 * Cg := mul_le_mul_of_nonneg_left h1 hs2
    have hinner : ∀ i ∈ B, ∑ l ∈ B.filter (fun l => i < l),
        s2 * Sparse.mu (‖(γ T i).1 - (γ T l).1‖ / ε) *
          ‖Work.jump (mx_fam S k (fun _ => T) X V) T (γ T l).1 (γ T l).2‖
        ≤ (B.card : ℝ) * (s2 * Cg) := by
      intro i hi
      calc _ ≤ ∑ l ∈ B.filter (fun l => i < l), s2 * Cg :=
            Finset.sum_le_sum fun l hl => hterm i hi l hl
        _ = ((B.filter (fun l => i < l)).card : ℝ) * (s2 * Cg) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B.card : ℝ) * (s2 * Cg) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hs2 hCg)
            exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ ∑ i ∈ B, (B.card : ℝ) * (s2 * Cg) := Finset.sum_le_sum hinner
      _ = (B.card : ℝ) * ((B.card : ℝ) * (s2 * Cg)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k0 * (k0 * (s2 * Cg)) := by
          exact mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard (mul_nonneg hs2 hCg))
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs2 hCg)) (le_trans (Nat.cast_nonneg _) hcard)
      _ = k0 ^ 2 * s2 * Cg := by ring
  · rw [Finset.sum_eq_zero fun τ hτ => key τ hτ (fun h => hTJ (h ▸ hτ))]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hs2) hCg

/-- The velocity Hessian as the second derivative of the function `w ↦ k(a, w)`. -/
theorem mxc_kH_norm (k : Phase → ℝ) (a b : Pos) :
    ‖mx_kH k a b‖ = ‖iteratedFDeriv ℝ 2 (fun w : Pos => k (a, w)) b‖ := by
  have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := fun w : Pos => k (a, w)) (x := b)
  rw [norm_iteratedFDeriv_one] at h1
  exact h1

/-- Sum of an affine expression over a finite set. -/
theorem mxc_sum_lin {ι : Type*} (F : Finset ι) (K T c : ℝ) (a : ι → ℝ) :
    ∑ j ∈ F, K * (T * a j + c) = K * T * ∑ j ∈ F, a j + K * c * (F.card : ℝ) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Per source: the `m`-th velocity derivative (`m = 2, 3`) of the test `gs` at a point,
split into the counted part (`N⁴` speed cut) and a remainder of size `N^(-12)`. -/
theorem mxc_term (M : ℕ) (G : ℝ)
    (hG : ∀ (vs W hh A0 bb ε s2 : ℝ) (x v : Pos) (m : ℕ), 0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb →
      0 < hh → 0 < ε → 0 ≤ s2 → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') v‖ ≤
        G * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c W v) ^ (m + 1) *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0))
    (vs W hh A0 bb ε s2 L : ℝ) (a b : Pos) (m N : ℕ) (hm2 : 2 ≤ m) (hm3 : m ≤ 3)
    (hW : 0 < W) (hW1 : W ≤ 1) (hvs : 0 ≤ vs) (hA : 0 ≤ A0) (hb : 0 < bb) (hh0 : 0 < hh)
    (hε : 0 < ε) (hs2 : 0 ≤ s2) (hL : 1 + Real.log (1 + 8 * hh / ε) ≤ L) (hN : (1 : ℝ) ≤ N) :
    ‖iteratedFDeriv ℝ m (fun v' => mx_gs vs W M hh A0 bb ε s2 a v') b‖ ≤
      |G| * L * s2 * ((1 / W) ^ (m + 1) *
        (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b ∧ ‖b‖ ≤ (N : ℝ) ^ 4 then mx_Gam vs W M b else 0) +
          1 / (N : ℝ) ^ 12) := by
  have hG' := hG vs W hh A0 bb ε s2 a b m hW hW1 hvs hA hb hh0 hε hs2 (by omega)
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have h8 : 0 ≤ 8 * hh / ε := by positivity
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 8 * hh / ε by linarith)
    linarith
  have hΓ0 : 0 ≤ mx_Gam vs W M b := (mx_Gam_pos hW hvs M b).le
  have hR0 : 0 ≤ √(mx_c W b) := Real.sqrt_nonneg _
  have hI0 : (0 : ℝ) ≤ (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hX0 : 0 ≤ mx_Gam vs W M b * √(mx_c W b) ^ (m + 1) *
      (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then (1 : ℝ) else 0) :=
    mul_nonneg (mul_nonneg hΓ0 (pow_nonneg hR0 _)) hI0
  have hX : mx_Gam vs W M b * √(mx_c W b) ^ (m + 1) *
      (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then (1 : ℝ) else 0) ≤
      (1 / W) ^ (m + 1) *
        (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b ∧ ‖b‖ ≤ (N : ℝ) ^ 4 then mx_Gam vs W M b else 0) +
          1 / (N : ℝ) ^ 12 := by
    have h12 : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 12 := by positivity
    have hfar : (0 : ℝ) ≤ (1 / W) ^ (m + 1) *
        (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b ∧ ‖b‖ ≤ (N : ℝ) ^ 4 then mx_Gam vs W M b else 0) := by
      apply mul_nonneg (by positivity)
      split_ifs
      · exact hΓ0
      · exact le_rfl
    by_cases hb4 : ‖b‖ ≤ (N : ℝ) ^ 4
    · have hcv : mx_c W b ≤ (1 / W) ^ 2 := by
        unfold mx_c
        rw [one_div, inv_pow]
        exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖b‖])
      have hRW : √(mx_c W b) ≤ 1 / W :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hcv⟩
      have hRp : √(mx_c W b) ^ (m + 1) ≤ (1 / W) ^ (m + 1) :=
        pow_le_pow_left₀ hR0 hRW (m + 1)
      by_cases hI : ‖a‖ ≤ 2 * mx_pw hh A0 bb W b
      · rw [if_pos hI, if_pos ⟨hI, hb4⟩]
        nlinarith [mul_le_mul_of_nonneg_left hRp hΓ0]
      · rw [if_neg hI, if_neg (fun h => hI h.1)]
        nlinarith
    · have hb2 : (N : ℝ) ^ 4 ≤ ‖b‖ := le_of_lt (not_le.mp hb4)
      have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN
      have hcv : mx_c W b ≤ (1 / (N : ℝ) ^ 4) ^ 2 := by
        unfold mx_c
        rw [one_div, inv_pow]
        have hsq : ((N : ℝ) ^ 4) ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (by positivity) hb2 2
        exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg W])
      have hRf : √(mx_c W b) ≤ 1 / (N : ℝ) ^ 4 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hcv⟩
      have hle1 : 1 / (N : ℝ) ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hN4
      have hRp : √(mx_c W b) ^ (m + 1) ≤ (1 / (N : ℝ) ^ 4) ^ 3 :=
        (pow_le_pow_left₀ hR0 hRf (m + 1)).trans (pow_le_pow_of_le_one (by positivity) hle1 (by omega))
      have he : (1 / (N : ℝ) ^ 4) ^ 3 = 1 / (N : ℝ) ^ 12 := by
        rw [div_pow, one_pow, ← pow_mul]
      rw [he] at hRp
      have hΓ1 : mx_Gam vs W M b ≤ 1 := mxs_gam_le_one vs W M b hvs
      have hI1 : (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have hXR : mx_Gam vs W M b * √(mx_c W b) ^ (m + 1) *
          (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then (1 : ℝ) else 0) ≤ √(mx_c W b) ^ (m + 1) := by
        have h1 : mx_Gam vs W M b * √(mx_c W b) ^ (m + 1) ≤ √(mx_c W b) ^ (m + 1) := by
          nlinarith [pow_nonneg hR0 (m + 1)]
        nlinarith [pow_nonneg hR0 (m + 1), mul_nonneg hΓ0 (pow_nonneg hR0 (m + 1))]
      have hfar' : (0 : ℝ) ≤ (1 / W) ^ (m + 1) *
          (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b ∧ ‖b‖ ≤ (N : ℝ) ^ 4 then mx_Gam vs W M b else 0) := hfar
      linarith
  have hGL : G * (1 + Real.log (1 + 8 * hh / ε)) ≤ |G| * L :=
    (mul_le_mul_of_nonneg_right (le_abs_self G) hLg0).trans (mul_le_mul_of_nonneg_left hL (abs_nonneg G))
  calc _ ≤ G * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M b * √(mx_c W b) ^ (m + 1) *
          (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then 1 else 0) := hG'
    _ = (G * (1 + Real.log (1 + 8 * hh / ε))) * (s2 * (mx_Gam vs W M b * √(mx_c W b) ^ (m + 1) *
          (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then (1 : ℝ) else 0))) := by ring
    _ ≤ (|G| * L) * (s2 * (mx_Gam vs W M b * √(mx_c W b) ^ (m + 1) *
          (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then (1 : ℝ) else 0))) :=
        mul_le_mul_of_nonneg_right hGL (mul_nonneg hs2 hX0)
    _ = |G| * L * s2 * (mx_Gam vs W M b * √(mx_c W b) ^ (m + 1) *
          (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b then (1 : ℝ) else 0)) := by ring
    _ ≤ |G| * L * s2 * ((1 / W) ^ (m + 1) *
        (if ‖a‖ ≤ 2 * mx_pw hh A0 bb W b ∧ ‖b‖ ≤ (N : ℝ) ^ 4 then mx_Gam vs W M b else 0) +
          1 / (N : ℝ) ^ 12) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (abs_nonneg G) (by linarith)) hs2)

set_option maxHeartbeats 400000 in
/-- **Item (a).** The box bound of `Hg` and `D³` of the family of all sources, with the count `hcount`. -/
theorem mxc_Hg_bound (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ) (Cs : ℝ) (ps : ℕ) :
    ∃ (C : ℝ) (p : ℕ) (N₀ : ℕ), 0 ≤ C ∧ ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      (∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 6 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) ∧ ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4
          then x.Gam M (q.2 - x.V j u) else 0) ≤ Cs * logScale N ^ ps) →
      ∀ u ∈ Icc 0 x.t, ∀ x' v : Pos, Work.Box N (2 * 3) x' v →
        ‖Work.Hg (x.gP M) u x' v‖ + x.pars.U * ‖iteratedFDeriv ℝ 3 (fun v => x.gP M u (x', v)) v‖
          ≤ C * logScale N ^ p * x.s2 / (sc eW N) ^ 3 := by
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨G, hG⟩ := mx_gs_a1 M
  refine ⟨2 * (|G| * CL * (|Cs| + 1)), pL + ps, Nh, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (abs_nonneg G) hCL)
      (by linarith [abs_nonneg Cs]))
  intro f N hN hN2 x hx hcount u hu x' v hbox
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNh : Nh ≤ N := hN
  have hII := mxi_hh_facts N hN0 x.κ
  have hhpos : 0 < x.hh := hII.1
  have hA0' : 0 ≤ x.A0 := hII.2.1
  have hbb : 0 < x.bb := hII.2.2
  have hWp : 0 < sc eW N := mx_sc_pos eW N hN0
  have hW1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eW, eta])
  have hhb : x.hh ≤ 1 := hhle N hNh hN2 x.κ
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hL := hLg N hN2 x.hh x.D.ε hhpos hhb hεb hε
  have hL1 : (1 : ℝ) ≤ logScale N := mxa_L1 N hN2
  have hvs : 0 ≤ x.vs := mxs_vs_nonneg hN2 x
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) :=
    mx_gs_contDiff x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 hWp hW1 hvs hA0' hbb hhpos hε
  -- the point `(x', v)` lies in the box of the count
  have hb6 : ∀ y : Pos, ‖y‖ ≤ (N : ℝ) ^ (((2 * 3 : ℕ)) : ℝ) → ‖y‖ ≤ (N : ℝ) ^ 6 := fun y hy => by
    have e : ((2 * 3 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast] at hy
    exact hy
  obtain ⟨hb1, hb2⟩ := hbox
  have hq : ‖((x', v) : Phase)‖ ≤ (N : ℝ) ^ 6 := norm_prod_le_iff.2 ⟨hb6 _ hb1, hb6 _ hb2⟩
  have hc := hcount u hu (x', v) hq
  -- the Hessian and the third derivative as sums over the sources
  have hHg : Work.Hg (x.gP M) u x' v = ∑ j ∈ x.J.filter (fun j => u < x.t),
      mx_kH (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2)
        (x' - x.X j u) (v - x.V j u) := by
    unfold mx_Par.gP
    exact mx_fam_Hg x.J _ hk (fun _ => x.t) x.X x.V u x' v
  have hD3 : ‖iteratedFDeriv ℝ 3 (fun v => x.gP M u (x', v)) v‖ ≤
      ∑ j ∈ x.J.filter (fun j => u < x.t), ‖iteratedFDeriv ℝ 3
        (fun w => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 (x' - x.X j u) w) (v - x.V j u)‖ := by
    unfold mx_Par.gP
    exact mx_fam_D3 x.J _ hk (fun _ => x.t) x.X x.V u x' v
  have hU : x.pars.U = sc eW N := rfl
  rw [hU]
  -- abbreviations
  set W := sc eW N with hWdef
  set L := CL * logScale N ^ pL with hLdef
  set S := x.J.filter (fun j => u < x.t) with hSdef
  have hLnn : 0 ≤ L := mul_nonneg hCL (pow_nonneg (by linarith) _)
  have hL' : 1 + Real.log (1 + 8 * x.hh / x.D.ε) ≤ L := hL
  have hterm2 : ∀ j ∈ S, ‖iteratedFDeriv ℝ 2 (fun w => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 (x' - x.X j u) w) (v - x.V j u)‖ ≤
      |G| * L * x.s2 * ((1 / W) ^ 3 *
        (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0) + 1 / (N : ℝ) ^ 12) := by
    intro j _
    exact mxc_term M G hG x.vs W x.hh x.A0 x.bb x.D.ε x.s2 L (x' - x.X j u) (v - x.V j u) 2 N le_rfl (by norm_num)
      hWp hW1 hvs hA0' hbb hhpos hε hs2 hL' hN1
  have hterm3 : ∀ j ∈ S, ‖iteratedFDeriv ℝ 3 (fun w => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 (x' - x.X j u) w) (v - x.V j u)‖ ≤
      |G| * L * x.s2 * ((1 / W) ^ 4 *
        (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0) + 1 / (N : ℝ) ^ 12) := by
    intro j _
    exact mxc_term M G hG x.vs W x.hh x.A0 x.bb x.D.ε x.s2 L (x' - x.X j u) (v - x.V j u) 3 N (by norm_num) le_rfl
      hWp hW1 hvs hA0' hbb hhpos hε hs2 hL' hN1
  -- the indicator sum over the sources
  have hnn : ∀ j ∈ x.J, (0 : ℝ) ≤ (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0) := by
    intro j _
    split_ifs
    · exact (mx_Gam_pos hWp hvs M _).le
    · exact le_rfl
  have hA : ∑ j ∈ S, (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0) ≤ |Cs| * logScale N ^ ps := by
    calc _ ≤ ∑ j ∈ x.J, (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ => hnn j hj)
      _ ≤ Cs * logScale N ^ ps := hc
      _ ≤ |Cs| * logScale N ^ ps := mul_le_mul_of_nonneg_right (le_abs_self Cs) (by positivity)
  have hcardS : (S.card : ℝ) ≤ N := by
    have : S.card ≤ N := (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast this
  have hWpos : (0 : ℝ) < W := hWp
  have hT1 : (1 : ℝ) ≤ (1 / W) ^ 3 := one_le_pow₀ (by rw [le_div_iff₀ hWpos]; linarith)
  have hcN : (N : ℝ) * (1 / (N : ℝ) ^ 12) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ hN1 (by norm_num)
  have hWpos : (0 : ℝ) < W := hWp
  have hWne : W ≠ 0 := hWpos.ne'
  have hY : (1 : ℝ) ≤ (1 / W) ^ 3 := hT1
  have hPs : (1 : ℝ) ≤ logScale N ^ ps := one_le_pow₀ hL1
  have hKnn : 0 ≤ |G| * L * x.s2 := mul_nonneg (mul_nonneg (abs_nonneg G) hLnn) hs2
  have hc0 : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 12 := by positivity
  have hcc : |G| * L * x.s2 * (1 / (N : ℝ) ^ 12) * (S.card : ℝ) ≤ |G| * L * x.s2 := by
    have h1 : (1 / (N : ℝ) ^ 12) * (S.card : ℝ) ≤ 1 :=
      calc (1 / (N : ℝ) ^ 12) * (S.card : ℝ) ≤ (1 / (N : ℝ) ^ 12) * N :=
            mul_le_mul_of_nonneg_left hcardS hc0
        _ = N * (1 / (N : ℝ) ^ 12) := mul_comm _ _
        _ ≤ 1 := hcN
    calc |G| * L * x.s2 * (1 / (N : ℝ) ^ 12) * (S.card : ℝ)
        = |G| * L * x.s2 * ((1 / (N : ℝ) ^ 12) * (S.card : ℝ)) := by ring
      _ ≤ |G| * L * x.s2 * 1 := mul_le_mul_of_nonneg_left h1 hKnn
      _ = |G| * L * x.s2 := mul_one _
  have hHgb : ‖Work.Hg (x.gP M) u x' v‖ ≤ |G| * L * x.s2 * (1 / W) ^ 3 *
      (∑ j ∈ S, (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0)) +
      |G| * L * x.s2 * (1 / (N : ℝ) ^ 12) * (S.card : ℝ) := by
    rw [hHg]
    calc _ ≤ ∑ j ∈ S, ‖mx_kH (fun z : Phase => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2)
            (x' - x.X j u) (v - x.V j u)‖ := norm_sum_le _ (fun j => mx_kH (fun z : Phase => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) (x' - x.X j u) (v - x.V j u))
      _ = ∑ j ∈ S, ‖iteratedFDeriv ℝ 2 (fun w => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 (x' - x.X j u) w)
            (v - x.V j u)‖ := Finset.sum_congr rfl (fun j _ => mxc_kH_norm (fun z : Phase => mx_gs x.vs W M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) (x' - x.X j u) (v - x.V j u))
      _ ≤ ∑ j ∈ S, |G| * L * x.s2 * ((1 / W) ^ 3 *
            (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0)
              + 1 / (N : ℝ) ^ 12) := Finset.sum_le_sum hterm2
      _ = _ := mxc_sum_lin S _ _ _ _
  have hD3b : ‖iteratedFDeriv ℝ 3 (fun v => x.gP M u (x', v)) v‖ ≤ |G| * L * x.s2 * (1 / W) ^ 4 *
      (∑ j ∈ S, (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0)) +
      |G| * L * x.s2 * (1 / (N : ℝ) ^ 12) * (S.card : ℝ) := by
    refine hD3.trans ?_
    calc _ ≤ ∑ j ∈ S, |G| * L * x.s2 * ((1 / W) ^ 4 *
            (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0)
              + 1 / (N : ℝ) ^ 12) := Finset.sum_le_sum hterm3
      _ = _ := mxc_sum_lin S _ _ _ _
  have hWD : W * ‖iteratedFDeriv ℝ 3 (fun v => x.gP M u (x', v)) v‖ ≤ |G| * L * x.s2 * (1 / W) ^ 3 *
      (∑ j ∈ S, (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0)) +
      |G| * L * x.s2 * (1 / (N : ℝ) ^ 12) * (S.card : ℝ) := by
    have hW4 : W * (1 / W) ^ 4 = (1 / W) ^ 3 := by field_simp
    calc W * ‖iteratedFDeriv ℝ 3 (fun v => x.gP M u (x', v)) v‖
        ≤ W * (|G| * L * x.s2 * (1 / W) ^ 4 *
          (∑ j ∈ S, (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0)) +
          |G| * L * x.s2 * (1 / (N : ℝ) ^ 12) * (S.card : ℝ)) := mul_le_mul_of_nonneg_left hD3b hWpos.le
      _ = |G| * L * x.s2 * (W * (1 / W) ^ 4) *
          (∑ j ∈ S, (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0)) +
          W * (|G| * L * x.s2 * (1 / (N : ℝ) ^ 12) * (S.card : ℝ)) := by ring
      _ ≤ _ := by
          rw [hW4]
          have h2 : W * (|G| * L * x.s2 * (1 / (N : ℝ) ^ 12) * (S.card : ℝ)) ≤
              |G| * L * x.s2 * (1 / (N : ℝ) ^ 12) * (S.card : ℝ) :=
            mul_le_of_le_one_left (mul_nonneg (mul_nonneg hKnn hc0) (Nat.cast_nonneg _)) hW1
          linarith
  have hA2 : |G| * L * x.s2 * (1 / W) ^ 3 *
      (∑ j ∈ S, (if ‖x' - x.X j u‖ ≤ 2 * x.pwv (v - x.V j u) ∧ ‖v - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (v - x.V j u) else 0))
      ≤ |G| * L * x.s2 * (1 / W) ^ 3 * (|Cs| * logScale N ^ ps) :=
    mul_le_mul_of_nonneg_left hA (mul_nonneg hKnn (by positivity))
  have hK1 : |G| * L * x.s2 ≤ |G| * L * x.s2 * (1 / W) ^ 3 * logScale N ^ ps := by
    have hTP : (1 : ℝ) ≤ (1 / W) ^ 3 * logScale N ^ ps := one_le_mul_of_one_le_of_one_le hY hPs
    calc |G| * L * x.s2 = |G| * L * x.s2 * 1 := (mul_one _).symm
      _ ≤ |G| * L * x.s2 * ((1 / W) ^ 3 * logScale N ^ ps) := mul_le_mul_of_nonneg_left hTP hKnn
      _ = _ := by ring
  have eR : 2 * (|G| * CL * (|Cs| + 1)) * logScale N ^ (pL + ps) * x.s2 / W ^ 3 =
      2 * (|G| * L * x.s2 * (1 / W) ^ 3 * (|Cs| * logScale N ^ ps)) +
        2 * (|G| * L * x.s2 * (1 / W) ^ 3 * logScale N ^ ps) := by
    rw [hLdef, pow_add]
    ring
  rw [eR]
  linarith [hHgb, hWD, hA2, hK1, hcc]


end ChaosF.Proofs
