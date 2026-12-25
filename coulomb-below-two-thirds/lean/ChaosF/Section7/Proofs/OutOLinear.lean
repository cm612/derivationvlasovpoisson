module

public import ChaosF.Section7.Proofs.OutOApply

/-! # Linearity of the outer sums with a fixed visit radius -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

def out_o_YControl {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ : ℝ) (S : Finset (Fin N)) (R : out_o_Row N) (A : ℝ) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ p : Fin N → Fin N → Fin N → ℝ,
    (∀ i ∈ S, ∀ j ∈ S.erase i, ∀ k ∈ (S.erase i).erase j, ∀ J K : Finset (Fin N),
      Disjoint J K → J ∪ K = ((Finset.univ.erase i).erase j).erase k →
      p i j k ≤ R J Z (Z i) + R J Z (Z k) + (R K Z (Z i) + R K Z (Z k))) →
    ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L b Z y κ z (Icc L.I.b L.T') i j *
      ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k * p i j k ≤
        A * (N * scTau N ^ 3 * L.sq)


theorem out_o_W_nonneg {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (i j : Fin N) :
    0 ≤ Ww F L b Z y κ z (Icc L.I.b L.T') i j := by
  unfold Ww
  split
  · exact div_nonneg (by unfold charge; positivity) (sq_nonneg _)
  · exact le_rfl

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (S : Finset (Fin N))

abbrev out_o_Triple (N : ℕ) := Fin N → Fin N → Fin N → ℝ

noncomputable def out_o_sum (p : out_o_Triple N) :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L b Z y κ z (Icc L.I.b L.T') i j *
    ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k * p i j k

theorem out_o_sum_add (p q : out_o_Triple N) :
    out_o_sum F L b Z y κ z S (fun i j k => p i j k + q i j k) =
      out_o_sum F L b Z y κ z S p + out_o_sum F L b Z y κ z S q := by
  simp only [out_o_sum,mul_add,Finset.sum_add_distrib]

theorem out_o_sum_mul (a : ℝ) (p : out_o_Triple N) :
    out_o_sum F L b Z y κ z S (fun i j k => a * p i j k) =
      a * out_o_sum F L b Z y κ z S p := by
  simp only [out_o_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

theorem out_o_sum_mono (p q : out_o_Triple N)
    (h : ∀ i ∈ S, ∀ j ∈ S.erase i, ∀ k ∈ (S.erase i).erase j, p i j k ≤ q i j k) :
    out_o_sum F L b Z y κ z S p ≤ out_o_sum F L b Z y κ z S q :=
  Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h i hi j hj k hk)
      (out_o_tw_nonneg ..)) (out_o_W_nonneg ..)

def out_o_dir (i j : Fin N) := scRdir N ≤ L.I.pr F.E b (Z i) (Z j)

noncomputable def out_o_filt (p : out_o_Triple N) (i j k : Fin N) :=
  if out_o_dir F L b Z i j then p i j k else 0

theorem out_o_sum_filt (p : out_o_Triple N) :
    out_o_sum F L b Z y κ z S (out_o_filt F L b Z p) =
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
        Ww F L b Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k * p i j k := by
  unfold out_o_sum
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : scRdir N ≤ L.I.pr F.E b (Z i) (Z j) <;> simp [out_o_filt,out_o_dir,h]

end ChaosF.Proofs
