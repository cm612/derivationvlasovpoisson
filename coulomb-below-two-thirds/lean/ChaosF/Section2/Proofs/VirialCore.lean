module

public import ChaosF.Section2.Proofs.VirialArrayRate

/-! # Part F, Section 2: the pointwise and integrated transport bound (node F-V1)

`vr_pointwise` is the array bound at one time, with the speed term absorbed by the choice `U = (24/c) k s`; `vr_core_integral`
integrates it over `[a,b]` against the pair rates `D_ij` (Part D's bookkeeping, with the constants of `vr_c`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open RepulsiveChaos

lemma vr_speed_le {ι : Type*} (S : Finset ι) (F : ι → ι → ℝ) (V : ι → Pos) (s : ℝ)
    (hs : 0 < s) (hF0 : ∀ i l, 0 ≤ F i l) :
    ∑ i ∈ S, ∑ l ∈ S, F i l*‖V i-V l‖ ≤ s*(∑ i ∈ S, ∑ l ∈ S, F i l*(1+‖V i-V l‖/s)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro l _
  have h1 : F i l*(‖V i-V l‖/s) ≤ F i l*(1+‖V i-V l‖/s) :=
    mul_le_mul_of_nonneg_left (by linarith [(norm_nonneg (V i - V l))]) (hF0 i l)
  calc F i l*‖V i-V l‖ = s*(F i l*(‖V i-V l‖/s)) := by field_simp
    _ ≤ s*(F i l*(1+‖V i-V l‖/s)) := mul_le_mul_of_nonneg_left h1 hs.le

/-- The pointwise transport bound: `(c/2) W <= R + 12 k E`. -/
theorem vr_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι] (Cb η ε U s k : ℝ) (S : Finset ι)
    (X V Acc ext : ι → Pos) (F : ι → ι → ℝ)
    (hCb : 0 < Cb) (hη : 0 < η) (hε : 0 < ε) (hs : 0 < s) (hk : 1 ≤ k)
    (hcard : (S.card : ℝ) ≤ k) (hUdef : U = 24/vr_c Cb*k*s)
    (hF0 : ∀ i l, 0 ≤ F i l) (hFs : ∀ i l, F i l = F l i) (hFd : ∀ i, F i i = 0)
    (hsep : ∀ i l, i ≠ l → η ≤ ‖X i-X l‖)
    (hcap : ∀ i l, F i l ≤ Cb*s^2*ε/(ε+‖X i-X l‖)^2)
    (hacc : ∀ i, Acc i = (∑ l ∈ S, (F i l/‖X i-X l‖) • (X i-X l)) + ext i) :
    (vr_c Cb/2)*(∑ i ∈ S, ∑ l ∈ S, F i l*(1+‖V i-V l‖/s)) ≤
      (∑ i ∈ S, ∑ l ∈ S, virialPairRate η ε U (X i-X l) (V i-V l) (Acc i-Acc l)) +
        12*k*(∑ i ∈ S, ‖ext i‖) := by
  have hc := vr_c_pos hCb
  have hcle := vr_c_le hCb
  have hM : 1 ≤ 24/vr_c Cb := by rw [le_div_iff₀ hc]; linarith [hcle.1]
  have hsU : s ≤ U := by
    rw [hUdef]; exact le_mul_of_one_le_left hs.le (one_le_mul_of_one_le_of_one_le hM hk)
  have hpt := vr_array_rate S X V Acc ext F η ε U s Cb hCb hη hε hs hsU hF0 hFs hFd hsep hcap hacc
  have hspeed := vr_speed_le S F V s hs hF0
  have hW0 : 0 ≤ ∑ i ∈ S, ∑ l ∈ S, F i l*(1+‖V i-V l‖/s) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (hF0 i l) (by positivity)
  have hE0 : 0 ≤ ∑ i ∈ S, ‖ext i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hcoef : 12*(S.card:ℝ)/U ≤ vr_c Cb/(2*s) := by
    have e : vr_c Cb*(24/vr_c Cb*k*s) = 24*k*s := by field_simp
    have hpos : 0 < 24/vr_c Cb*k*s := by positivity
    rw [hUdef, div_le_div_iff₀ hpos (by positivity)]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hcard hs.le]
  have hsp0 : 0 ≤ ∑ i ∈ S, ∑ l ∈ S, F i l*‖V i-V l‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => mul_nonneg (hF0 i l) (norm_nonneg _)
  have hfin : 12*(S.card:ℝ)/U*(∑ i ∈ S, ∑ l ∈ S, F i l*‖V i-V l‖) ≤ (vr_c Cb/2)*(∑ i ∈ S, ∑ l ∈ S, F i l*(1+‖V i-V l‖/s)) := by
    calc 12*(S.card:ℝ)/U*(∑ i ∈ S, ∑ l ∈ S, F i l*‖V i-V l‖)
        ≤ vr_c Cb/(2*s)*(∑ i ∈ S, ∑ l ∈ S, F i l*‖V i-V l‖) :=
          mul_le_mul_of_nonneg_right hcoef hsp0
      _ ≤ vr_c Cb/(2*s)*(s*(∑ i ∈ S, ∑ l ∈ S, F i l*(1+‖V i-V l‖/s))) :=
          mul_le_mul_of_nonneg_left hspeed (by positivity)
      _ = (vr_c Cb/2)*(∑ i ∈ S, ∑ l ∈ S, F i l*(1+‖V i-V l‖/s)) := by field_simp
  have hk12 : 12*(S.card:ℝ)*(∑ i ∈ S, ‖ext i‖) ≤ 12*k*(∑ i ∈ S, ‖ext i‖) :=
    mul_le_mul_of_nonneg_right (by linarith) hE0
  have hc2 : (vr_c Cb/2)*(∑ i ∈ S, ∑ l ∈ S, F i l*(1+‖V i-V l‖/s)) ≤
      (∑ i ∈ S, ∑ l ∈ S, virialPairRate η ε U (X i-X l) (V i-V l) (Acc i-Acc l)) +
        12*k*(∑ i ∈ S, ‖ext i‖) + (vr_c Cb/2)*(∑ i ∈ S, ∑ l ∈ S, F i l*(1+‖V i-V l‖/s)) - (vr_c Cb/2)*(∑ i ∈ S, ∑ l ∈ S, F i l*(1+‖V i-V l‖/s)) := by
    linarith
  linarith

end ChaosF.Proofs
