module

public import ChaosF.Setting.Basic
public import ChaosF.Section3.Proofs.MxBeta
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Part F, Section 3: packing of the exponential weight over the lattice (FILE MxPack, prefix `mx_`)

Sums of `mx_be` over translates of the lattice `(ℤ³ + (1/2,…,1/2))²` are uniformly bounded, and so
are the tails `R ≤ ‖p − pt e‖`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The lattice point `n + (1/2,1/2,1/2)` in `Pos`. -/
noncomputable def mx_lat (n : Fin 3 → ℤ) : Pos := WithLp.toLp 2 (fun i => (n i : ℝ) + 1 / 2)

/-- The phase lattice point attached to an index `e = (n, m)`. -/
noncomputable def mx_pt (e : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : Phase := (mx_lat e.1, mx_lat e.2)

lemma mx_lat_apply (n : Fin 3 → ℤ) (i : Fin 3) : mx_lat n i = (n i : ℝ) + 1 / 2 := by
  simp [mx_lat]

/-- Summability of `k ↦ exp(-λ|k|)` on `ℤ`. -/
lemma mx_summable_abs {l : ℝ} (hl : 0 < l) : Summable (fun k : ℤ => Real.exp (-(l * |(k : ℝ)|))) := by
  have hr0 : 0 ≤ Real.exp (-l) := (Real.exp_pos _).le
  have hr1 : Real.exp (-l) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hform : ∀ n : ℕ, Real.exp (-(l * |((n : ℤ) : ℝ)|)) = Real.exp (-l) ^ n := by
    intro n
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    ring
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  apply Summable.of_nat_of_neg
  · exact hgeo.congr (fun n => (hform n).symm)
  · have hneg : ∀ n : ℕ, Real.exp (-(l * |(((-(n : ℤ)) : ℤ) : ℝ)|)) = Real.exp (-l) ^ n := by
      intro n
      rw [← hform n]
      congr 2
      push_cast
      rw [abs_neg]
    exact hgeo.congr (fun n => (hneg n).symm)

/-- One-dimensional packing: sums over finite sets of `ℤ` of `exp(-λ|k+c|)` are bounded
uniformly in `c` and in the finite set. -/
lemma mx_pack1 {l : ℝ} (hl : 0 < l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ, ∀ T : Finset ℤ,
      ∑ k ∈ T, Real.exp (-(l * |(k : ℝ) + c|)) ≤ K := by
  set K0 : ℝ := ∑' j : ℤ, Real.exp (-(l * |(j : ℝ)|)) with hK0
  have hs := mx_summable_abs hl
  have hK0nn : 0 ≤ K0 := tsum_nonneg (fun j => (Real.exp_pos _).le)
  refine ⟨Real.exp l * K0, mul_nonneg (Real.exp_pos _).le hK0nn, fun c T => ?_⟩
  set m : ℤ := ⌊c⌋ with hm
  have hfl : (m : ℝ) ≤ c ∧ c < m + 1 := ⟨Int.floor_le c, Int.lt_floor_add_one c⟩
  have hpt : ∀ k : ℤ, Real.exp (-(l * |(k : ℝ) + c|)) ≤
      Real.exp l * Real.exp (-(l * |((k + m : ℤ) : ℝ)|)) := by
    intro k
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : |((k + m : ℤ) : ℝ)| ≤ |(k : ℝ) + c| + 1 := by
      push_cast
      have : |(k : ℝ) + m| - |(k : ℝ) + c| ≤ |((k : ℝ) + m) - ((k : ℝ) + c)| :=
        abs_sub_abs_le_abs_sub _ _
      have h2 : |((k : ℝ) + m) - ((k : ℝ) + c)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hfl.1, hfl.2]
      linarith
    nlinarith [abs_nonneg ((k : ℝ) + c), abs_nonneg ((k + m : ℤ) : ℝ), hl]
  have hsum : ∑ k ∈ T, Real.exp (-(l * |(k : ℝ) + c|)) ≤
      Real.exp l * ∑ k ∈ T, Real.exp (-(l * |((k + m : ℤ) : ℝ)|)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hpt k)
  have hmap : ∑ k ∈ T, Real.exp (-(l * |((k + m : ℤ) : ℝ)|)) ≤ K0 := by
    have e := Finset.sum_map T (addRightEmbedding m) (fun j : ℤ => Real.exp (-(l * |(j : ℝ)|)))
    simp only [addRightEmbedding_apply] at e
    rw [← e]
    exact Summable.sum_le_tsum _ (fun j _ => (Real.exp_pos _).le) hs
  calc ∑ k ∈ T, Real.exp (-(l * |(k : ℝ) + c|))
      ≤ Real.exp l * ∑ k ∈ T, Real.exp (-(l * |((k + m : ℤ) : ℝ)|)) := hsum
    _ ≤ Real.exp l * K0 := mul_le_mul_of_nonneg_left hmap (Real.exp_pos _).le

/-- The coordinate factors of the weight in the first and second component. -/
noncomputable def mx_A (l : ℝ) (p : Phase) (n : Fin 3 → ℤ) : ℝ :=
  ∏ i, Real.exp (-((l / 6) * |(n i : ℝ) + (1 / 2 - p.1 i)|))

noncomputable def mx_B (l : ℝ) (p : Phase) (n : Fin 3 → ℤ) : ℝ :=
  ∏ i, Real.exp (-((l / 6) * |(n i : ℝ) + (1 / 2 - p.2 i)|))

lemma mx_pointwise {l : ℝ} (hl : 0 < l) (p : Phase)
    (e : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    Real.exp (-(l * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2)))
      ≤ mx_A l p e.1 * mx_B l p e.2 := by
  set x := (p - mx_pt e).1 with hxdef
  set y := (p - mx_pt e).2 with hydef
  have hx : ∀ i, |x i| = |(e.1 i : ℝ) + (1 / 2 - p.1 i)| := by
    intro i
    rw [← abs_neg, hxdef]
    congr 1
    simp [mx_pt, mx_lat_apply]
    ring
  have hy : ∀ i, |y i| = |(e.2 i : ℝ) + (1 / 2 - p.2 i)| := by
    intro i
    rw [← abs_neg, hydef]
    congr 1
    simp [mx_pt, mx_lat_apply]
    ring
  set ρ := √(1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) with hρ
  have hρx : ‖x‖ ≤ ρ := Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg y])
  have hρy : ‖y‖ ≤ ρ := Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg x])
  have hcx : ∀ i, |x i| ≤ ρ := fun i =>
    (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le x i).trans hρx)
  have hcy : ∀ i, |y i| ≤ ρ := fun i =>
    (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le y i).trans hρy)
  have h1 : ∑ i, |x i| ≤ 3 * ρ := by
    calc ∑ i, |x i| ≤ ∑ _i : Fin 3, ρ := Finset.sum_le_sum (fun i _ => hcx i)
      _ = 3 * ρ := by simp
  have h2 : ∑ i, |y i| ≤ 3 * ρ := by
    calc ∑ i, |y i| ≤ ∑ _i : Fin 3, ρ := Finset.sum_le_sum (fun i _ => hcy i)
      _ = 3 * ρ := by simp
  have hle : -(l * ρ) ≤ -((l / 6) * (∑ i, |x i| + ∑ i, |y i|)) := by
    nlinarith
  have hsplit : -((l / 6) * (∑ i, |x i| + ∑ i, |y i|))
      = ∑ i, -((l / 6) * |x i|) + ∑ i, -((l / 6) * |y i|) := by
    simp only [mul_add, Finset.mul_sum, neg_add, Finset.sum_neg_distrib]
  unfold mx_A mx_B
  calc Real.exp (-(l * ρ))
      ≤ Real.exp (-((l / 6) * (∑ i, |x i| + ∑ i, |y i|))) := Real.exp_le_exp.2 hle
    _ = Real.exp (∑ i, -((l / 6) * |x i|)) * Real.exp (∑ i, -((l / 6) * |y i|)) := by
        rw [hsplit, Real.exp_add]
    _ = (∏ i, Real.exp (-((l / 6) * |(e.1 i : ℝ) + (1 / 2 - p.1 i)|))) *
          ∏ i, Real.exp (-((l / 6) * |(e.2 i : ℝ) + (1 / 2 - p.2 i)|)) := by
        rw [Real.exp_sum, Real.exp_sum]
        simp only [hx, hy]

/-- Uniform packing of `exp(-l ρ(p - pt e))` over any finite family of lattice indices. -/
lemma mx_pack_gen {l : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Phase) (𝒞 : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ))),
      ∑ e ∈ 𝒞, Real.exp (-(l * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) ≤ C := by
  obtain ⟨K, hK0, hK⟩ := mx_pack1 (l := l / 6) (by positivity)
  refine ⟨K ^ 3 * K ^ 3, by positivity, fun p 𝒞 => ?_⟩
  set M : ℤ := ∑ e ∈ 𝒞, (∑ i, |e.1 i| + ∑ i, |e.2 i|) with hMdef
  have hN : ∀ e ∈ 𝒞, ∑ i, |e.1 i| + ∑ i, |e.2 i| ≤ M := fun e he =>
    Finset.single_le_sum (f := fun e : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      ∑ i, |e.1 i| + ∑ i, |e.2 i|) (fun e _ => by positivity) he
  have hnn1 : ∀ e : (Fin 3 → ℤ) × (Fin 3 → ℤ), 0 ≤ ∑ i, |e.1 i| := fun e =>
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hnn2 : ∀ e : (Fin 3 → ℤ) × (Fin 3 → ℤ), 0 ≤ ∑ i, |e.2 i| := fun e =>
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set T : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-M) M) with hT
  have hsub : 𝒞 ⊆ T ×ˢ T := by
    intro e he
    have hc1 : ∀ i, |e.1 i| ≤ M := by
      intro i
      have := Finset.single_le_sum (f := fun j => |e.1 j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
      linarith [hN e he, hnn2 e]
    have hc2 : ∀ i, |e.2 i| ≤ M := by
      intro i
      have := Finset.single_le_sum (f := fun j => |e.2 j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
      linarith [hN e he, hnn1 e]
    rw [Finset.mem_product, hT, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨fun i => Finset.mem_Icc.2 (abs_le.1 (hc1 i)),
      fun i => Finset.mem_Icc.2 (abs_le.1 (hc2 i))⟩
  have hsumA : ∀ (p : Phase), ∑ n ∈ T, mx_A l p n ≤ K ^ 3 := by
    intro p
    have hprod : ∑ n ∈ T, mx_A l p n = ∏ i : Fin 3,
        ∑ k ∈ Finset.Icc (-M) M, Real.exp (-((l / 6) * |(k : ℝ) + (1 / 2 - p.1 i)|)) := by
      rw [hT, Finset.prod_univ_sum (fun _ : Fin 3 => Finset.Icc (-M) M)
        (fun (i : Fin 3) (k : ℤ) => Real.exp (-((l / 6) * |(k : ℝ) + (1 / 2 - p.1 i)|)))]
      rfl
    rw [hprod]
    calc ∏ i : Fin 3, ∑ k ∈ Finset.Icc (-M) M, Real.exp (-((l / 6) * |(k : ℝ) + (1 / 2 - p.1 i)|))
        ≤ ∏ _i : Fin 3, K := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun k _ => (Real.exp_pos _).le))
            (fun i _ => hK _ _)
      _ = K ^ 3 := by simp
  have hsumB : ∀ (p : Phase), ∑ n ∈ T, mx_B l p n ≤ K ^ 3 := by
    intro p
    have hprod : ∑ n ∈ T, mx_B l p n = ∏ i : Fin 3,
        ∑ k ∈ Finset.Icc (-M) M, Real.exp (-((l / 6) * |(k : ℝ) + (1 / 2 - p.2 i)|)) := by
      rw [hT, Finset.prod_univ_sum (fun _ : Fin 3 => Finset.Icc (-M) M)
        (fun (i : Fin 3) (k : ℤ) => Real.exp (-((l / 6) * |(k : ℝ) + (1 / 2 - p.2 i)|)))]
      rfl
    rw [hprod]
    calc ∏ i : Fin 3, ∑ k ∈ Finset.Icc (-M) M, Real.exp (-((l / 6) * |(k : ℝ) + (1 / 2 - p.2 i)|))
        ≤ ∏ _i : Fin 3, K := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun k _ => (Real.exp_pos _).le))
            (fun i _ => hK _ _)
      _ = K ^ 3 := by simp
  calc ∑ e ∈ 𝒞, Real.exp (-(l * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2)))
      ≤ ∑ e ∈ 𝒞, mx_A l p e.1 * mx_B l p e.2 :=
        Finset.sum_le_sum (fun e _ => mx_pointwise hl p e)
    _ ≤ ∑ e ∈ T ×ˢ T, mx_A l p e.1 * mx_B l p e.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ =>
          mul_nonneg (Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le))
            (Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)))
    _ = (∑ n ∈ T, mx_A l p n) * ∑ n ∈ T, mx_B l p n := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
    _ ≤ K ^ 3 * K ^ 3 := by
        apply mul_le_mul (hsumA p) (hsumB p)
        · exact Finset.sum_nonneg (fun n _ => Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le))
        · positivity

/-- Packing of the exponential weight over the lattice. -/
theorem mx_be_pack : ∃ C : ℝ, ∀ p : Phase, ∀ 𝒞 : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)),
    ∑ e ∈ 𝒞, mx_be (p - mx_pt e) ≤ C := by
  obtain ⟨C, -, hC⟩ := mx_pack_gen (l := 1) one_pos
  exact ⟨C, fun p 𝒞 => by simpa [mx_be] using hC p 𝒞⟩

/-- Tails of the packing: only the indices with `R ≤ ‖p - pt e‖` contribute, with decay. -/
theorem mx_be_tail : ∃ C : ℝ, ∀ (p : Phase) (𝒞 : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ))) (R : ℝ),
    0 ≤ R → ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖), mx_be (p - mx_pt e)
      ≤ C * Real.exp (-R / 4) := by
  obtain ⟨C, hC0, hC⟩ := mx_pack_gen (l := 1 / 2) (by norm_num)
  refine ⟨C, fun p 𝒞 R hR => ?_⟩
  have hstep : ∀ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖), mx_be (p - mx_pt e) ≤
      Real.exp (-(R / 2)) * Real.exp (-((1 / 2) * √(1 + ‖(p - mx_pt e).1‖ ^ 2 +
        ‖(p - mx_pt e).2‖ ^ 2))) := by
    intro e he
    rw [Finset.mem_filter] at he
    set q := p - mx_pt e with hq
    set ρ := √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) with hρ
    have hqρ : ‖q‖ ≤ ρ := by
      rw [Prod.norm_def]
      refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
      · nlinarith [norm_nonneg q.2]
      · nlinarith [norm_nonneg q.1]
    have hRρ : R ≤ ρ := he.2.trans hqρ
    have hE : Real.exp (-((1 / 2) * ρ)) ≤ Real.exp (-(R / 2)) :=
      Real.exp_le_exp.2 (by linarith)
    have hEpos : 0 ≤ Real.exp (-((1 / 2) * ρ)) := (Real.exp_pos _).le
    have hmb : mx_be q = Real.exp (-((1 / 2) * ρ)) * Real.exp (-((1 / 2) * ρ)) := by
      rw [← Real.exp_add]
      congr 1
      simp only [mx_be, hρ]
      ring
    rw [hmb]
    exact mul_le_mul_of_nonneg_right hE hEpos
  calc ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖), mx_be (p - mx_pt e)
      ≤ ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖), Real.exp (-(R / 2)) *
          Real.exp (-((1 / 2) * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) :=
        Finset.sum_le_sum hstep
    _ = Real.exp (-(R / 2)) * ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖),
          Real.exp (-((1 / 2) * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(R / 2)) * ∑ e ∈ 𝒞,
          Real.exp (-((1 / 2) * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun e _ _ => (Real.exp_pos _).le)
    _ ≤ Real.exp (-(R / 2)) * C := mul_le_mul_of_nonneg_left (hC p 𝒞) (Real.exp_pos _).le
    _ ≤ Real.exp (-R / 4) * C := by
        apply mul_le_mul_of_nonneg_right _ hC0
        exact Real.exp_le_exp.2 (by linarith)
    _ = C * Real.exp (-R / 4) := mul_comm _ _

end ChaosF.Proofs
