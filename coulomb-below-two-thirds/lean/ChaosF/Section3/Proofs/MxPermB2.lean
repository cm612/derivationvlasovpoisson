module

public import ChaosF.Section3.Proofs.MxPermB1
public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxG1E
public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.MxBalA2
public import ChaosF.Section3.Proofs.MxNum

/-! # Part F, Section 3: the spatial part of the permanent test, pair bounds (FILE MxPermB2, prefix `mxb_`)

* `mxb_Ag_pair`: the expansion of the difference of two `Work.Ag` of a family in one direction;
* `mxb_GsBound`, `mxb_gs_pair`: the bound of `mx_gs_a2` summed over the sources;
* `mxb_term`: the split of `mx_Tq` into the three terms, each bounded;
* `mxb_pair`: the bound of one pair of current particles;
* `mxb_count`, `mxb_logL`: the counting bound from `mxd_SumStmt` and the logarithm bound. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The difference of the velocity derivatives of a family of sources, in one direction, as a sum over the present sources. -/
lemma mxb_Ag_pair {N : ℕ} (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (S : Finset (Fin N)) (τ : Fin N → ℝ)
    (X V : Fin N → ℝ → Pos) (u : ℝ) (a b c w : Pos) :
    (Work.Ag (mx_fam S k τ X V) u a c - Work.Ag (mx_fam S k τ X V) u b c) w =
      ∑ j ∈ S.filter (fun j => u < τ j), (fderiv ℝ (fun v' => k (a - X j u, v')) (c - V j u) w
        - fderiv ℝ (fun v' => k (b - X j u, v')) (c - V j u) w) := by
  have hd : Differentiable ℝ k := hk.differentiable (by simp)
  have e : (Work.Ag (mx_fam S k τ X V) u a c - Work.Ag (mx_fam S k τ X V) u b c) w =
      Work.Ag (mx_fam S k τ X V) u a c w - Work.Ag (mx_fam S k τ X V) u b c w := rfl
  rw [e, mx_fam_Ag S k hk τ X V u a c w, mx_fam_Ag S k hk τ X V u b c w,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mx_fd_snd hd, mx_fd_snd hd]

/-- The bound of `mx_gs_a2` for one pair, summed over the sources `S` (constant `Cg`, the common factor `κ₀`). -/
def mxb_GsBound (N M : ℕ) (Cg : ℝ) : Prop :=
  ∀ (vs W hh A0 bb ε s2 κ₀ φ : ℝ) (S : Finset (Fin N)) (X V : Fin N → Pos) (a b c : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 → 0 ≤ κ₀ → 0 ≤ φ →
    φ * ‖a - b‖ ^ 2 ≤ κ₀ →
    -(∑ j ∈ S, (fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 (a - X j) v') (c - V j) (φ • (a - b))
        - fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 (b - X j) v') (c - V j) (φ • (a - b)))) ≤
      Cg * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ *
        ∑ j ∈ S, mx_Gam vs W M (c - V j) * mx_Tq hh A0 bb W ε (a - X j) (b - X j) (c - V j)

lemma mxb_gs_pair (M : ℕ) : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ N' : ℕ, mxb_GsBound N' M Cg := by
  obtain ⟨C, hC⟩ := mx_gs_a2 M
  refine ⟨max C 0, le_max_right _ _, fun N' vs W hh A0 bb ε s2 κ₀ φ S X V a b c hW hW1 hvs hA0 hb hh0 hε hs2 hκ hφ hκ2 => ?_⟩
  have hL : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have := mx_log_nonneg hε (ρ := 8 * hh) (by linarith); linarith
  have key : ∀ j ∈ S, -(fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 (a - X j) v') (c - V j) (φ • (a - b))
        - fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 (b - X j) v') (c - V j) (φ • (a - b))) ≤
      max C 0 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ *
        (mx_Gam vs W M (c - V j) * mx_Tq hh A0 bb W ε (a - X j) (b - X j) (c - V j))) := by
    intro j _
    have h := hC vs W hh A0 bb ε s2 κ₀ φ (a - X j) (b - X j) (c - V j) hW hW1 hvs hA0 hb hh0 hε hs2 hκ hφ
      (by rw [sub_sub_sub_cancel_right]; exact hκ2)
    rw [sub_sub_sub_cancel_right] at h
    have hG : 0 ≤ mx_Gam vs W M (c - V j) := (mx_Gam_pos hW hvs M _).le
    have hT : 0 ≤ mx_Tq hh A0 bb W ε (a - X j) (b - X j) (c - V j) := mxb_Tq_nonneg hε _ _ _
    have hY : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ *
        (mx_Gam vs W M (c - V j) * mx_Tq hh A0 bb W ε (a - X j) (b - X j) (c - V j)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hL hs2) hκ) (mul_nonneg hG hT)
    have hCY := mul_le_mul_of_nonneg_right (le_max_left C 0) hY
    have e : -(C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ * mx_Gam vs W M (c - V j)) *
        mx_Tq hh A0 bb W ε (a - X j) (b - X j) (c - V j) =
        -(C * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ *
          (mx_Gam vs W M (c - V j) * mx_Tq hh A0 bb W ε (a - X j) (b - X j) (c - V j)))) := by ring
    rw [e] at h
    linarith
  have hsum' : ∑ j ∈ S, max C 0 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ *
        (mx_Gam vs W M (c - V j) * mx_Tq hh A0 bb W ε (a - X j) (b - X j) (c - V j)))
      = max C 0 * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ *
        ∑ j ∈ S, mx_Gam vs W M (c - V j) * mx_Tq hh A0 bb W ε (a - X j) (b - X j) (c - V j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [← Finset.sum_neg_distrib]
  exact (Finset.sum_le_sum key).trans (le_of_eq hsum')

/-- The three terms of `mx_Tq` against `Gam`, with the factor `s2`. -/
lemma mxb_term (vs : ℝ) (M : ℕ) {hh A0 bb W ε s2 : ℝ} (hW : 0 < W) (hh0 : 0 < hh) (hε : 0 < ε)
    (hs2 : 0 ≤ s2) (hvs : 0 ≤ vs) (hA0 : 0 ≤ A0) (hb : 0 < bb) (hbb : 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb)
    (x x' v : Pos) :
    s2 * (mx_Gam vs W M v * mx_Tq hh A0 bb W ε x x' v) ≤
      (1 / W ^ 2) * (s2 * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v / (ε + ‖x‖) *
          (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0)) +
      (1 / (hh * W ^ 2)) * (s2 * (mx_Gam vs W M v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0))) +
      (1 / (hh * W ^ 2)) * (s2 * (mx_Gam vs W M v * ∫ s in (0:ℝ)..(1:ℝ),
          (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) := by
  have hG : 0 ≤ mx_Gam vs W M v := (mx_Gam_pos hW hvs M v).le
  have hc : 0 ≤ mx_c W v := by unfold mx_c; positivity
  have hcW : mx_c W v ≤ 1 / W ^ 2 := by
    unfold mx_c; rw [one_div]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖v‖])
  have hcpw : mx_c W v / mx_pw hh A0 bb W v ≤ 1 / (hh * W ^ 2) := mxb_cpw hh A0 bb W hh0 hW hA0 hb hbb v
  have hI : 0 ≤ ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => by split_ifs <;> norm_num)
  have hX : 0 ≤ s2 * mx_Gam vs W M v := mul_nonneg hs2 hG
  have F1 : s2 * mx_Gam vs W M v * (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) *
      (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0)) ≤
      (1 / W ^ 2) * (s2 * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v / (ε + ‖x‖) *
          (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0)) := by
    have hY : 0 ≤ s2 * mx_Gam vs W M v * ‖v‖ ^ 2 / (ε + ‖x‖) := by
      apply div_nonneg (mul_nonneg hX (sq_nonneg _)); linarith [norm_nonneg x]
    split_ifs
    · rw [mul_one, mul_one]
      calc s2 * mx_Gam vs W M v * (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖))
          = (s2 * mx_Gam vs W M v * ‖v‖ ^ 2 / (ε + ‖x‖)) * (mx_c W v * mx_c W v) := by ring
        _ ≤ (s2 * mx_Gam vs W M v * ‖v‖ ^ 2 / (ε + ‖x‖)) * (mx_c W v * (1 / W ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcW hc) hY
        _ = (1 / W ^ 2) * (s2 * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v / (ε + ‖x‖)) := by ring
    · simp
  have F2 : s2 * mx_Gam vs W M v * (mx_c W v / mx_pw hh A0 bb W v *
      (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) ≤
      (1 / (hh * W ^ 2)) * (s2 * (mx_Gam vs W M v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) := by
    have hZ : 0 ≤ s2 * (mx_Gam vs W M v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
      mul_nonneg hs2 (mul_nonneg hG (by split_ifs <;> norm_num))
    calc s2 * mx_Gam vs W M v * (mx_c W v / mx_pw hh A0 bb W v *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))
        = (mx_c W v / mx_pw hh A0 bb W v) * (s2 * (mx_Gam vs W M v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) := by ring
      _ ≤ (1 / (hh * W ^ 2)) * (s2 * (mx_Gam vs W M v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) :=
          mul_le_mul_of_nonneg_right hcpw hZ
  have F3 : s2 * mx_Gam vs W M v * (mx_c W v / mx_pw hh A0 bb W v * ∫ s in (0:ℝ)..(1:ℝ),
      (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) ≤
      (1 / (hh * W ^ 2)) * (s2 * (mx_Gam vs W M v * ∫ s in (0:ℝ)..(1:ℝ),
          (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) := by
    have hZ : 0 ≤ s2 * (mx_Gam vs W M v * ∫ s in (0:ℝ)..(1:ℝ),
        (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
      mul_nonneg hs2 (mul_nonneg hG hI)
    calc s2 * mx_Gam vs W M v * (mx_c W v / mx_pw hh A0 bb W v * ∫ s in (0:ℝ)..(1:ℝ),
          (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))
        = (mx_c W v / mx_pw hh A0 bb W v) * (s2 * (mx_Gam vs W M v * ∫ s in (0:ℝ)..(1:ℝ),
          (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) := by ring
      _ ≤ (1 / (hh * W ^ 2)) * (s2 * (mx_Gam vs W M v * ∫ s in (0:ℝ)..(1:ℝ),
          (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) :=
          mul_le_mul_of_nonneg_right hcpw hZ
  have hsplit : s2 * (mx_Gam vs W M v * mx_Tq hh A0 bb W ε x x' v) =
      s2 * mx_Gam vs W M v * (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) *
          (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0)) +
      s2 * mx_Gam vs W M v * (mx_c W v / mx_pw hh A0 bb W v *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) +
      s2 * mx_Gam vs W M v * (mx_c W v / mx_pw hh A0 bb W v * ∫ s in (0:ℝ)..(1:ℝ),
          (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := by
    unfold mx_Tq; ring
  rw [hsplit]
  linarith [F1, F2, F3]

/-- Multiplication of a number with an indicator. -/
lemma mxb_mul_ite (g : ℝ) (P : Prop) [Decidable P] : g * (if P then 1 else 0) = if P then g else 0 := by
  split_ifs <;> ring

/-- The bound of one pair of current particles, from `mxb_GsBound`, `mxb_term` and the counts `K`. -/
lemma mxb_pair (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (M : ℕ) (Cg : ℝ) (hCg0 : 0 ≤ Cg) (hCg : mxb_GsBound N M Cg)
    (vs W hh A0 bb ε s2 K : ℝ) (hW : 0 < W) (hW1 : W ≤ 1) (hvs : 0 ≤ vs) (hA0 : 0 ≤ A0) (hb : 0 < bb)
    (hh0 : 0 < hh) (hε : 0 < ε) (hs2 : 0 ≤ s2) (hK0 : 0 ≤ K)
    (hbb : 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb) (hc : 0 ≤ charge N) (hsd : charge N / ε = s2)
    (τ : Fin N → ℝ) (S : Finset (Fin N)) (X V : Fin N → ℝ → Pos) (u : ℝ) (a b c : Pos)
    (hK1 : ∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
        (if ‖a - X j u‖ ≤ 2 * mx_pw hh A0 bb W (c - V j u) then 1 else 0) ≤ K)
    (hK2 : ∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
        ∫ s in (0:ℝ)..(1:ℝ), (if ‖(b - X j u) + s • ((a - X j u) - (b - X j u))‖ ≤
          2 * mx_pw hh A0 bb W (c - V j u) then (1:ℝ) else 0) ≤ K) :
    -((Work.Ag (mx_fam S (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) τ X V) u a c
        - Work.Ag (mx_fam S (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) τ X V) u b c)
        (charge N • coreForce ζ ε (a - b))) ≤
      Cg * (1 + Real.log (1 + 8 * hh / ε)) * 8 *
        (s2 / W ^ 2 * (∑ j ∈ S.filter (fun j => u < τ j), s2 * mx_Gam vs W M (c - V j u) * ‖c - V j u‖ ^ 2 *
            mx_c W (c - V j u) / (ε + ‖a - X j u‖) *
            (if ‖a - X j u‖ ≤ mx_pw hh A0 bb W (c - V j u) then 1 else 0)) +
          2 * s2 ^ 2 * K / (hh * W ^ 2)) := by
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_gs vs W M hh A0 bb ε s2 z.1 z.2) :=
    mx_gs_contDiff vs W M hh A0 bb ε s2 hW hW1 hvs hA0 hb hh0 hε
  obtain ⟨φ, hφ0, hφe, hφn⟩ := mxb_force ζ hζ hε hc (a - b)
  have hAg := mxb_Ag_pair _ hk S τ X V u a b c (charge N • coreForce ζ ε (a - b))
  rw [hφe] at hAg
  rw [hφe, hAg]
  have hκ2 : φ * ‖a - b‖ ^ 2 ≤ 8 * s2 := by
    have h := hφn
    rw [show 8 * charge N / ε = 8 * s2 by rw [← hsd]; ring] at h
    exact h
  have hG := hCg vs W hh A0 bb ε s2 (8 * s2) φ (S.filter (fun j => u < τ j)) (fun j => X j u)
    (fun j => V j u) a b c hW hW1 hvs hA0 hb hh0 hε hs2 (by linarith) hφ0 hκ2
  beta_reduce at hG
  have hL : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have := mx_log_nonneg hε (ρ := 8 * hh) (by linarith); linarith
  have hpos : 0 ≤ 1 / (hh * W ^ 2) := (one_div_pos.2 (mul_pos hh0 (pow_pos hW 2))).le
  have hsumT : s2 * (∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
        mx_Tq hh A0 bb W ε (a - X j u) (b - X j u) (c - V j u)) ≤
      (1 / W ^ 2) * (∑ j ∈ S.filter (fun j => u < τ j), s2 * mx_Gam vs W M (c - V j u) * ‖c - V j u‖ ^ 2 *
            mx_c W (c - V j u) / (ε + ‖a - X j u‖) *
            (if ‖a - X j u‖ ≤ mx_pw hh A0 bb W (c - V j u) then 1 else 0)) +
      (1 / (hh * W ^ 2)) * (s2 * ∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
        (if ‖a - X j u‖ ≤ 2 * mx_pw hh A0 bb W (c - V j u) then 1 else 0)) +
      (1 / (hh * W ^ 2)) * (s2 * ∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
        ∫ s in (0:ℝ)..(1:ℝ), (if ‖(b - X j u) + s • ((a - X j u) - (b - X j u))‖ ≤
          2 * mx_pw hh A0 bb W (c - V j u) then (1:ℝ) else 0)) := by
    calc s2 * (∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
          mx_Tq hh A0 bb W ε (a - X j u) (b - X j u) (c - V j u))
        = ∑ j ∈ S.filter (fun j => u < τ j), s2 * (mx_Gam vs W M (c - V j u) *
          mx_Tq hh A0 bb W ε (a - X j u) (b - X j u) (c - V j u)) := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ S.filter (fun j => u < τ j), ((1 / W ^ 2) * (s2 * mx_Gam vs W M (c - V j u) * ‖c - V j u‖ ^ 2 *
            mx_c W (c - V j u) / (ε + ‖a - X j u‖) *
            (if ‖a - X j u‖ ≤ mx_pw hh A0 bb W (c - V j u) then 1 else 0)) +
          (1 / (hh * W ^ 2)) * (s2 * (mx_Gam vs W M (c - V j u) *
            (if ‖a - X j u‖ ≤ 2 * mx_pw hh A0 bb W (c - V j u) then 1 else 0))) +
          (1 / (hh * W ^ 2)) * (s2 * (mx_Gam vs W M (c - V j u) * ∫ s in (0:ℝ)..(1:ℝ),
            (if ‖(b - X j u) + s • ((a - X j u) - (b - X j u))‖ ≤
              2 * mx_pw hh A0 bb W (c - V j u) then (1:ℝ) else 0)))) :=
          Finset.sum_le_sum (fun j _ => mxb_term vs M hW hh0 hε hs2 hvs hA0 hb hbb _ _ _)
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_add_distrib]
  have eK1 : (1 / (hh * W ^ 2)) * (s2 * ∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
        (if ‖a - X j u‖ ≤ 2 * mx_pw hh A0 bb W (c - V j u) then 1 else 0)) ≤
      (1 / (hh * W ^ 2)) * (s2 * K) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1 hs2) hpos
  have eK2 : (1 / (hh * W ^ 2)) * (s2 * ∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
        ∫ s in (0:ℝ)..(1:ℝ), (if ‖(b - X j u) + s • ((a - X j u) - (b - X j u))‖ ≤
          2 * mx_pw hh A0 bb W (c - V j u) then (1:ℝ) else 0)) ≤ (1 / (hh * W ^ 2)) * (s2 * K) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK2 hs2) hpos
  have hKey : s2 * (∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
        mx_Tq hh A0 bb W ε (a - X j u) (b - X j u) (c - V j u)) ≤
      (1 / W ^ 2) * (∑ j ∈ S.filter (fun j => u < τ j), s2 * mx_Gam vs W M (c - V j u) * ‖c - V j u‖ ^ 2 *
            mx_c W (c - V j u) / (ε + ‖a - X j u‖) *
            (if ‖a - X j u‖ ≤ mx_pw hh A0 bb W (c - V j u) then 1 else 0)) +
      2 * ((1 / (hh * W ^ 2)) * (s2 * K)) := by linarith [hsumT, eK1, eK2]
  have hM : 0 ≤ Cg * (1 + Real.log (1 + 8 * hh / ε)) * 8 * s2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hCg0 hL) (by norm_num)) hs2
  have hfin : Cg * (1 + Real.log (1 + 8 * hh / ε)) * s2 * (8 * s2) *
        (∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
          mx_Tq hh A0 bb W ε (a - X j u) (b - X j u) (c - V j u)) ≤
      Cg * (1 + Real.log (1 + 8 * hh / ε)) * 8 *
        (s2 / W ^ 2 * (∑ j ∈ S.filter (fun j => u < τ j), s2 * mx_Gam vs W M (c - V j u) * ‖c - V j u‖ ^ 2 *
            mx_c W (c - V j u) / (ε + ‖a - X j u‖) *
            (if ‖a - X j u‖ ≤ mx_pw hh A0 bb W (c - V j u) then 1 else 0)) +
          2 * s2 ^ 2 * K / (hh * W ^ 2)) := by
    calc Cg * (1 + Real.log (1 + 8 * hh / ε)) * s2 * (8 * s2) *
          (∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
            mx_Tq hh A0 bb W ε (a - X j u) (b - X j u) (c - V j u))
        = (Cg * (1 + Real.log (1 + 8 * hh / ε)) * 8 * s2) * (s2 *
          (∑ j ∈ S.filter (fun j => u < τ j), mx_Gam vs W M (c - V j u) *
            mx_Tq hh A0 bb W ε (a - X j u) (b - X j u) (c - V j u))) := by ring
      _ ≤ (Cg * (1 + Real.log (1 + 8 * hh / ε)) * 8 * s2) * ((1 / W ^ 2) *
            (∑ j ∈ S.filter (fun j => u < τ j), s2 * mx_Gam vs W M (c - V j u) * ‖c - V j u‖ ^ 2 *
            mx_c W (c - V j u) / (ε + ‖a - X j u‖) *
            (if ‖a - X j u‖ ≤ mx_pw hh A0 bb W (c - V j u) then 1 else 0)) +
          2 * ((1 / (hh * W ^ 2)) * (s2 * K))) := mul_le_mul_of_nonneg_left hKey hM
      _ = _ := by ring
  linarith [hG, hfin]

/-- The logarithm of the test: `1 + log(1 + 8hh/ε) ≤ 6 logScale N` for `hh ≤ 1` and `N^{-3} ≤ ε`. -/
lemma mxb_logL {hh ε : ℝ} (hN2 : 2 ≤ N) (hh0 : 0 ≤ hh) (hh1 : hh ≤ 1) (hε : 0 < ε)
    (hεN : (N : ℝ) ^ (-((3 : ℕ) : ℝ)) ≤ ε) : 1 + Real.log (1 + 8 * hh / ε) ≤ 6 * logScale N := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have h3 : (N : ℝ) ^ (-((3 : ℕ) : ℝ)) = ((N : ℝ) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast]
  rw [h3] at hεN
  have h1ε : 1 / ε ≤ (N : ℝ) ^ 3 := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((N : ℝ) ^ 3)⁻¹) hεN
    simpa using this
  have hq : 8 * hh / ε ≤ 8 * (N : ℝ) ^ 3 := by
    have e : 8 * hh / ε = 8 * hh * (1 / ε) := by ring
    rw [e]
    exact mul_le_mul (by linarith) h1ε (one_div_pos.2 hε).le (by norm_num)
  have hpos : 0 < 1 + 8 * hh / ε := by
    have := div_nonneg (by linarith : (0 : ℝ) ≤ 8 * hh) hε.le
    linarith
  have hb : 1 + 8 * hh / ε ≤ (2 * (N : ℝ)) ^ 5 := by
    have e5 : (2 * (N : ℝ)) ^ 5 = 32 * ((N : ℝ) ^ 3 * (N : ℝ) ^ 2) := by ring
    have h2' : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h3' : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have hmul : (N : ℝ) ^ 3 * 4 ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    rw [e5]
    linarith
  have hlog : Real.log (1 + 8 * hh / ε) ≤ 5 * logScale N := by
    have h1 := Real.log_le_log hpos hb
    rw [Real.log_pow] at h1
    have hs : logScale N = Real.log (2 * (N : ℝ)) := rfl
    rw [hs]
    push_cast at h1
    linarith
  have hone : 1 ≤ logScale N := by
    have hs : logScale N = Real.log (2 * (N : ℝ)) := rfl
    rw [hs]
    have he : Real.exp 1 ≤ 2 * (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by linarith)).2 he
  linarith


/-- Count bounds at two points of a pair: the sources at `a` and along the segment `[b, a]`. -/
lemma mxb_K12 (M : ℕ) (vs W hh A0 bb ε : ℝ) (hW : 0 < W) (hh0 : 0 < hh) (hε : 0 < ε) (hvs : 0 ≤ vs)
    (hA0 : 0 ≤ A0) (hb : 0 < bb) (hbb : 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb)
    (J S' : Finset (Fin N)) (hS : S' ⊆ J) (X V : Fin N → Pos) (K R : ℝ) (hR : 0 ≤ R)
    (hcnt : ∀ q : Phase, ‖q.1‖ ≤ R → ‖q.2‖ ≤ R → ∑ j ∈ J,
      (if ‖q.1 - X j‖ ≤ 2 * mx_pw hh A0 bb W (q.2 - V j) then mx_Gam vs W M (q.2 - V j) else 0) ≤ K)
    (a b c : Pos) (ha : ‖a‖ ≤ R) (hb' : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) :
    ∑ j ∈ S', mx_Gam vs W M (c - V j) * (if ‖a - X j‖ ≤ 2 * mx_pw hh A0 bb W (c - V j) then 1 else 0) ≤ K ∧
    ∑ j ∈ S', mx_Gam vs W M (c - V j) * ∫ s in (0:ℝ)..(1:ℝ), (if ‖(b - X j) + s • ((a - X j) - (b - X j))‖ ≤
          2 * mx_pw hh A0 bb W (c - V j) then (1:ℝ) else 0) ≤ K := by
  have hnn : ∀ j, 0 ≤ mx_Gam vs W M (c - V j) := fun j => (mx_Gam_pos hW hvs M _).le
  have hite : ∀ (P : Prop) [Decidable P] (g : ℝ), 0 ≤ g → 0 ≤ (if P then g else (0:ℝ)) := by
    intro P _ g hg; split_ifs <;> first | exact hg | exact le_rfl
  constructor
  · have h1 : ∑ j ∈ S', mx_Gam vs W M (c - V j) * (if ‖a - X j‖ ≤ 2 * mx_pw hh A0 bb W (c - V j) then 1 else 0)
        ≤ ∑ j ∈ J, mx_Gam vs W M (c - V j) * (if ‖a - X j‖ ≤ 2 * mx_pw hh A0 bb W (c - V j) then 1 else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hS
      intro j _ _
      apply mul_nonneg (hnn j)
      split_ifs <;> norm_num
    have h2 : ∑ j ∈ J, mx_Gam vs W M (c - V j) * (if ‖a - X j‖ ≤ 2 * mx_pw hh A0 bb W (c - V j) then 1 else 0)
        = ∑ j ∈ J, (if ‖(a, c).1 - X j‖ ≤ 2 * mx_pw hh A0 bb W ((a, c).2 - V j) then mx_Gam vs W M ((a, c).2 - V j) else 0) :=
      Finset.sum_congr rfl (fun j _ => by rw [mxb_mul_ite])
    rw [h2] at h1
    exact h1.trans (hcnt (a, c) ha hc)
  · have hf : ∀ j : Fin N, IntervalIntegrable (fun s : ℝ => if ‖(b - X j) + s • ((a - X j) - (b - X j))‖ ≤
          2 * mx_pw hh A0 bb W (c - V j) then (1:ℝ) else 0) volume 0 1 :=
      fun j => mxb_ite_int (b - X j) ((a - X j) - (b - X j)) (2 * mx_pw hh A0 bb W (c - V j))
    have hK : ∀ s ∈ Icc (0:ℝ) 1, ∑ j ∈ S', mx_Gam vs W M (c - V j) *
        (if ‖(b - X j) + s • ((a - X j) - (b - X j))‖ ≤ 2 * mx_pw hh A0 bb W (c - V j) then (1:ℝ) else 0) ≤ K := by
      intro s hs
      have hbs : ‖b + s • (a - b)‖ ≤ R := by
        have e : b + s • (a - b) = (1 - s) • b + s • a := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [e]
        calc ‖(1 - s) • b + s • a‖ ≤ ‖(1 - s) • b‖ + ‖s • a‖ := norm_add_le _ _
          _ = (1 - s) * ‖b‖ + s * ‖a‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (show (0:ℝ) ≤ 1 - s by linarith [hs.2]),
              Real.norm_of_nonneg hs.1]
          _ ≤ R := by
            nlinarith [mul_le_mul_of_nonneg_left hb' (show (0:ℝ) ≤ 1 - s by linarith [hs.2]),
              mul_le_mul_of_nonneg_left ha hs.1]
      have hvec : ∀ j : Fin N, (b - X j) + s • ((a - X j) - (b - X j)) = (b + s • (a - b)) - X j := by
        intro j; rw [sub_sub_sub_cancel_right]; abel
      have hterm : ∀ j : Fin N, mx_Gam vs W M (c - V j) *
          (if ‖(b - X j) + s • ((a - X j) - (b - X j))‖ ≤ 2 * mx_pw hh A0 bb W (c - V j) then (1:ℝ) else 0) =
          (if ‖(b + s • (a - b), c).1 - X j‖ ≤ 2 * mx_pw hh A0 bb W ((b + s • (a - b), c).2 - V j)
            then mx_Gam vs W M ((b + s • (a - b), c).2 - V j) else 0) := by
        intro j; rw [hvec j, mxb_mul_ite]
      calc ∑ j ∈ S', mx_Gam vs W M (c - V j) *
            (if ‖(b - X j) + s • ((a - X j) - (b - X j))‖ ≤ 2 * mx_pw hh A0 bb W (c - V j) then (1:ℝ) else 0)
          = ∑ j ∈ S', (if ‖(b + s • (a - b), c).1 - X j‖ ≤ 2 * mx_pw hh A0 bb W ((b + s • (a - b), c).2 - V j)
            then mx_Gam vs W M ((b + s • (a - b), c).2 - V j) else 0) :=
            Finset.sum_congr rfl (fun j _ => hterm j)
        _ ≤ ∑ j ∈ J, (if ‖(b + s • (a - b), c).1 - X j‖ ≤ 2 * mx_pw hh A0 bb W ((b + s • (a - b), c).2 - V j)
            then mx_Gam vs W M ((b + s • (a - b), c).2 - V j) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS (fun j _ _ => hite _ _ (hnn _))
        _ ≤ K := hcnt (b + s • (a - b), c) hbs hc
    exact mxb_seg_sum S' (fun j => mx_Gam vs W M (c - V j))
      (fun j s => if ‖(b - X j) + s • ((a - X j) - (b - X j))‖ ≤ 2 * mx_pw hh A0 bb W (c - V j) then (1:ℝ) else 0)
      K hf hK

end ChaosF.Proofs
