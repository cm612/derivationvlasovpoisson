module

public import RieszChaos.ProofsB.SignCore.SgqDefs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # SGQ Q6: inverse of a perturbed block-diagonal matrix (pure linear algebra). -/

@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter Topology Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Block-diagonal matrix with blocks `M e`, indexed by `ι × κ`. -/
def sgq6BD (M : ι → Matrix κ κ ℝ) : Matrix (ι × κ) (ι × κ) ℝ :=
  fun p q => if p.1 = q.1 then M p.1 p.2 q.2 else 0

theorem sgq6BD_one : sgq6BD (fun _ : ι => (1 : Matrix κ κ ℝ)) = (1 : Matrix (ι × κ) (ι × κ) ℝ) := by
  ext p q
  simp only [sgq6BD, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

theorem sgq6BD_mul (M N : ι → Matrix κ κ ℝ) :
    sgq6BD M * sgq6BD N = sgq6BD (fun e => M e * N e) := by
  ext p r
  simp only [sgq6BD, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : p.1 = r.1
  · simp [h, Matrix.mul_apply, ite_mul, mul_ite, Finset.sum_ite_eq]
  · simp [h, ite_mul, mul_ite, Finset.sum_ite_eq]

theorem sgq6_sum_ite (a : ι) (c : ℝ) :
    ∑ m : ι × κ, (if a = m.1 then c else 0) = (Fintype.card κ : ℝ) * c := by
  rw [Fintype.sum_prod_type]
  have hin : ∀ x : ι, ∑ _y : κ, (if a = x then c else 0) =
      if a = x then (Fintype.card κ : ℝ) * c else 0 := fun x => by
    split_ifs <;> simp [Finset.card_univ]
  simp only [hin]
  simp


/-- Contraction: a weighted bound `|N i j| ≤ a w i j` with `a (card X K + 1) < 1` forces `x = 0`
whenever `x = -N x`. -/
theorem sgq6_contract {X : Type*} [Fintype X] [DecidableEq X] (w : X → X → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (K a : ℝ) (hK0 : 0 ≤ K) (ha0 : 0 ≤ a) (hsub : ∀ i m j, w i m * w m j ≤ K * w i j)
    (hq : a * ((Fintype.card X : ℝ) * K + 1) < 1) (N : X → X → ℝ)
    (hN : ∀ i j, |N i j| ≤ a * w i j) (x : X → ℝ) (hx : ∀ i, x i = -∑ j, N i j * x j) :
    x = 0 := by
  have hQ0 : 0 ≤ (Fintype.card X : ℝ) * K + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X)) hK0
    linarith
  set Q : ℝ := (Fintype.card X : ℝ) * K + 1 with hQdef
  have hcK : (Fintype.card X : ℝ) * K ≤ Q := by rw [hQdef]; linarith
  set P : Matrix X X ℝ := fun i j => a * w i j with hPdef
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => mul_nonneg ha0 (hw i j)
  have hpow : ∀ n : ℕ, ∀ i k, (P ^ (n + 1)) i k ≤ a ^ (n + 1) * Q ^ n * w i k := by
    intro n
    induction n with
    | zero => intro i k; simp only [zero_add, pow_one, pow_zero, mul_one]; exact le_refl _
    | succ n ih =>
      intro i k
      rw [pow_succ P (n + 1), Matrix.mul_apply]
      have step : ∀ j, (P ^ (n + 1)) i j * P j k ≤ a ^ (n + 1 + 1) * Q ^ n * (w i j * w j k) := by
        intro j
        have h1 : (P ^ (n + 1)) i j * P j k ≤ (a ^ (n + 1) * Q ^ n * w i j) * (a * w j k) :=
          mul_le_mul (ih i j) (le_refl _) (hP0 j k)
            (mul_nonneg (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hQ0 _)) (hw i j))
        calc (P ^ (n + 1)) i j * P j k ≤ (a ^ (n + 1) * Q ^ n * w i j) * (a * w j k) := h1
          _ = a ^ (n + 1 + 1) * Q ^ n * (w i j * w j k) := by ring
      calc ∑ j, (P ^ (n + 1)) i j * P j k ≤ ∑ j, a ^ (n + 1 + 1) * Q ^ n * (w i j * w j k) :=
            Finset.sum_le_sum fun j _ => step j
        _ = a ^ (n + 1 + 1) * Q ^ n * ∑ j, w i j * w j k := by rw [Finset.mul_sum]
        _ ≤ a ^ (n + 1 + 1) * Q ^ n * ∑ _j : X, K * w i k := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hQ0 _))
            exact Finset.sum_le_sum fun j _ => hsub i j k
        _ = a ^ (n + 1 + 1) * Q ^ n * ((Fintype.card X : ℝ) * K) * w i k := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ a ^ (n + 1 + 1) * Q ^ n * Q * w i k := by
            apply mul_le_mul_of_nonneg_right _ (hw i k)
            exact mul_le_mul_of_nonneg_left hcK (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hQ0 _))
        _ = a ^ (n + 1 + 1) * Q ^ (n + 1) * w i k := by ring
  have hrow : ∀ i, |x i| ≤ ∑ j, P i j * |x j| := by
    intro i
    rw [hx i, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hN i j) (abs_nonneg _)
  have hvec : ∀ n : ℕ, ∀ i, |x i| ≤ ∑ k, (P ^ (n + 1)) i k * |x k| := by
    intro n
    induction n with
    | zero => intro i; simpa using hrow i
    | succ n ih =>
      intro i
      calc |x i| ≤ ∑ j, P i j * |x j| := hrow i
        _ ≤ ∑ j, P i j * ∑ k, (P ^ (n + 1)) j k * |x k| :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hP0 i j)
        _ = ∑ k, (P ^ (n + 1 + 1)) i k * |x k| := by
            rw [pow_succ' P (n + 1)]
            simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hW0 : 0 ≤ ∑ i, ∑ k, w i k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hw i k
  have hwle : ∀ i k, w i k ≤ ∑ i, ∑ k, w i k := by
    intro i k
    calc w i k ≤ ∑ k', w i k' := Finset.single_le_sum (fun k' _ => hw i k') (Finset.mem_univ k)
      _ ≤ ∑ i', ∑ k', w i' k' :=
          Finset.single_le_sum (f := fun i' => ∑ k', w i' k')
            (fun i' _ => Finset.sum_nonneg fun k' _ => hw i' k') (Finset.mem_univ i)
  have hS0 : 0 ≤ ∑ k, |x k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hbound : ∀ n : ℕ, ∀ i, |x i| ≤ (a * (∑ i, ∑ k, w i k) * (∑ k, |x k|)) * (a * Q) ^ n := by
    intro n i
    calc |x i| ≤ ∑ k, (P ^ (n + 1)) i k * |x k| := hvec n i
      _ ≤ ∑ k, (a ^ (n + 1) * Q ^ n * (∑ i, ∑ k, w i k)) * |x k| :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
            ((hpow n i k).trans (mul_le_mul_of_nonneg_left (hwle i k)
              (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hQ0 _)))) (abs_nonneg _)
      _ = a ^ (n + 1) * Q ^ n * (∑ i, ∑ k, w i k) * (∑ k, |x k|) := by rw [← Finset.mul_sum]
      _ = (a * (∑ i, ∑ k, w i k) * (∑ k, |x k|)) * (a * Q) ^ n := by rw [mul_pow]; ring
  have hq' : a * Q < 1 := hq
  have hlim : Filter.Tendsto (fun n : ℕ => (a * (∑ i, ∑ k, w i k) * (∑ k, |x k|)) * (a * Q) ^ n)
      Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg ha0 hQ0) hq').const_mul
      (a * (∑ i, ∑ k, w i k) * (∑ k, |x k|))
    simpa using this
  funext i
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' hlim (fun n => hbound n i)) (abs_nonneg _))

/-- Bound on a block row sum: the entries of `G` in row `p` are supported on the block of `p`. -/
theorem sgq6_block_sum (p : ι × κ) (K : ℝ) (hK0 : 0 ≤ K) (G Y : ι × κ → ℝ) (c : ℝ)
    (hG : ∀ m, |G m| ≤ if p.1 = m.1 then K else 0) (hY : ∀ m, p.1 = m.1 → |Y m| ≤ c) :
    |∑ m, G m * Y m| ≤ (Fintype.card κ : ℝ) * (K * c) := by
  calc |∑ m, G m * Y m| ≤ ∑ m, |G m * Y m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : ι × κ, (if p.1 = m.1 then K * c else 0) := Finset.sum_le_sum fun m _ => by
        rw [abs_mul]
        by_cases h : p.1 = m.1
        · have h1 := hG m
          rw [if_pos h] at h1
          rw [if_pos h]
          exact mul_le_mul h1 (hY m h) (abs_nonneg _) hK0
        · have h1 := hG m
          rw [if_neg h] at h1
          have h0 : |G m| = 0 := le_antisymm h1 (abs_nonneg _)
          rw [if_neg h, h0, zero_mul]
    _ = (Fintype.card κ : ℝ) * (K * c) := sgq6_sum_ite _ _


theorem sgq_inverse_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (v : Finset ι → ℝ) (A : Matrix (ι × κ) (ι × κ) ℝ),
      (∀ E, 0 ≤ v E) → (∀ e, v {e} = 1) → (∀ k k', 0 < v {k, k'}) →
      (∀ k m k', v {k, m} * v {m, k'} ≤ K * v {k, k'}) →
      (∀ e, IsUnit (sgqDiag A e).det) → (∀ e a a', |(sgqDiag A e)⁻¹ a a'| ≤ K) →
      (∀ i j : ι × κ, i.1 ≠ j.1 → |A i j| ≤ ε * v {i.1, j.1}) →
      IsUnit A.det ∧ ∀ i j, |A⁻¹ i j| ≤ C * v {i.1, j.1} := by
  obtain ⟨N', hN'⟩ : ∃ N' : ℝ, N' = (Fintype.card (ι × κ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨cκ, hcκ⟩ : ∃ c : ℝ, c = (Fintype.card κ : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N' := by rw [hN']; exact Nat.cast_nonneg _
  have hc0 : 0 ≤ cκ := by rw [hcκ]; exact Nat.cast_nonneg _
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (K + 1) ^ 2 * (N' + 1) ^ 3 * (cκ + 1) := ⟨_, rfl⟩
  have hK1 : 0 < K + 1 := by linarith
  have hθ : 0 < θ := by
    rw [hθdef]
    exact mul_pos (mul_pos (pow_pos hK1 2) (pow_pos (by linarith) 3)) (by linarith)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (2 * θ) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; exact div_pos one_pos (by linarith)
  have hεθ : ε * (2 * θ) = 1 := by rw [hεdef]; field_simp
  have hkey2 : cκ * K ^ 2 * N' ^ 3 ≤ θ := by
    have h1 : K ^ 2 ≤ (K + 1) ^ 2 := by nlinarith
    have h2 : N' ^ 3 ≤ (N' + 1) ^ 3 := pow_le_pow_left₀ hN0 (by linarith) 3
    have h4 : K ^ 2 * N' ^ 3 ≤ (K + 1) ^ 2 * (N' + 1) ^ 3 :=
      mul_le_mul h1 h2 (pow_nonneg hN0 3) (sq_nonneg _)
    calc cκ * K ^ 2 * N' ^ 3 = cκ * (K ^ 2 * N' ^ 3) := by ring
      _ ≤ (cκ + 1) * ((K + 1) ^ 2 * (N' + 1) ^ 3) :=
          mul_le_mul (by linarith) h4 (mul_nonneg (sq_nonneg K) (pow_nonneg hN0 3))
            (by linarith)
      _ = θ := by rw [hθdef]; ring
  have hkey1 : cκ * K * (N' * K + 1) ≤ θ := by
    have h6 : N' + 1 ≤ (N' + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h7 : K * (N' * K + 1) ≤ (K + 1) ^ 2 * (N' + 1) := by
      nlinarith [mul_nonneg hK hN0, sq_nonneg K, mul_nonneg (mul_nonneg hK hK) hN0]
    have h5 : K * (N' * K + 1) ≤ (K + 1) ^ 2 * (N' + 1) ^ 3 :=
      h7.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg _))
    calc cκ * K * (N' * K + 1) = cκ * (K * (N' * K + 1)) := by ring
      _ ≤ (cκ + 1) * ((K + 1) ^ 2 * (N' + 1) ^ 3) :=
          mul_le_mul (by linarith) h5 (mul_nonneg hK (by positivity)) (by linarith)
      _ = θ := by rw [hθdef]; ring
  have hsmall : cκ * K * ε * (N' * K + 1) < 1 := by
    have : cκ * K * ε * (N' * K + 1) = ε * (cκ * K * (N' * K + 1)) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hkey1 hε0.le
    nlinarith
  refine ⟨ε, 2 * N' ^ 2 * K, hε0, mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hK, ?_⟩
  intro v A hv0 hv1 hvpos hsub hdet hinv hA
  obtain ⟨D, hD⟩ : ∃ D : Matrix (ι × κ) (ι × κ) ℝ, D = sgq6BD (fun e => sgqDiag A e) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Matrix (ι × κ) (ι × κ) ℝ,
      G = sgq6BD (fun e => (sgqDiag A e)⁻¹) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Matrix (ι × κ) (ι × κ) ℝ, R = A - D := ⟨_, rfl⟩
  have hGD : G * D = 1 := by
    rw [hG, hD, sgq6BD_mul]
    have h : (fun e => (sgqDiag A e)⁻¹ * sgqDiag A e) = fun _ => (1 : Matrix κ κ ℝ) :=
      funext fun e => Matrix.nonsing_inv_mul _ (hdet e)
    rw [h, sgq6BD_one]
  have hRb : ∀ i j, |R i j| ≤ ε * v {i.1, j.1} := by
    intro i j
    obtain ⟨e, a⟩ := i
    obtain ⟨e', b⟩ := j
    by_cases h : e = e'
    · subst h
      have hR0 : R (e, a) (e, b) = 0 := by
        rw [hR, hD]; simp [sgq6BD, sgqDiag, Matrix.sub_apply]
      rw [hR0, abs_zero]
      exact mul_nonneg hε0.le (hv0 _)
    · have hD0 : D (e, a) (e', b) = 0 := by rw [hD]; simp [sgq6BD, h]
      have hRe : R (e, a) (e', b) = A (e, a) (e', b) := by rw [hR, Matrix.sub_apply, hD0, sub_zero]
      rw [hRe]
      exact hA (e, a) (e', b) h
  have hGb : ∀ p q, |G p q| ≤ if p.1 = q.1 then K else 0 := by
    intro p q
    by_cases h : p.1 = q.1
    · rw [if_pos h, hG]; simp only [sgq6BD, if_pos h]; exact hinv _ _ _
    · rw [if_neg h, hG]; simp [sgq6BD, h]
  have hker : ∀ y : ι × κ → ℝ, A *ᵥ y = 0 → y = 0 := by
    intro y hAy
    have hDy : D *ᵥ y = -(R *ᵥ y) := by
      have hDA : D = A - R := by rw [hR, sub_sub_cancel]
      rw [hDA, Matrix.sub_mulVec, hAy, zero_sub]
    have hy : y = -((G * R) *ᵥ y) := by
      calc y = G *ᵥ (D *ᵥ y) := by rw [Matrix.mulVec_mulVec, hGD, Matrix.one_mulVec]
        _ = -(G *ᵥ (R *ᵥ y)) := by rw [hDy, Matrix.mulVec_neg]
        _ = -((G * R) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    have hNm : ∀ i j, |(G * R) i j| ≤ cκ * K * ε * v {i.1, j.1} := by
      intro i j
      rw [Matrix.mul_apply]
      have hb := sgq6_block_sum i K hK (fun m => G i m) (fun m => R m j)
        (ε * v {i.1, j.1}) (fun m => hGb i m)
        (fun m hm => by have h := hRb m j; rw [← hm] at h; exact h)
      have hcu : (Fintype.card κ : ℝ) = cκ := hcκ.symm
      calc _ ≤ (Fintype.card κ : ℝ) * (K * (ε * v {i.1, j.1})) := hb
        _ = cκ * K * ε * v {i.1, j.1} := by rw [hcu]; ring
    have hx : ∀ i, y i = -∑ j, (G * R) i j * y j := by
      intro i
      have := congrFun hy i
      simpa [Matrix.mulVec, dotProduct] using this
    exact sgq6_contract (X := ι × κ) (fun i j => v {i.1, j.1}) (fun i j => hv0 _) K
      (cκ * K * ε) hK (mul_nonneg (mul_nonneg hc0 hK) hε0.le)
      (fun i m j => hsub i.1 m.1 j.1) (by rw [← hN']; exact hsmall) (G * R) hNm y hx
  have hdet0 : A.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hAy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hy0 (hker y hAy)
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hdet0
  refine ⟨hunit, ?_⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Matrix (ι × κ) (ι × κ) ℝ, B = A⁻¹ := ⟨_, rfl⟩
  rw [← hBdef]
  have hAB : A * B = 1 := by rw [hBdef]; exact Matrix.mul_nonsing_inv A hunit
  have hBeq : B = G - G * (R * B) := by
    have hDB : D * B = 1 - R * B := by
      have hDA : D = A - R := by rw [hR, sub_sub_cancel]
      rw [hDA, Matrix.sub_mul, hAB]
    calc B = (G * D) * B := by rw [hGD, one_mul]
      _ = G * (D * B) := by rw [mul_assoc]
      _ = G * (1 - R * B) := by rw [hDB]
      _ = G - G * (R * B) := by rw [mul_sub, mul_one]
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = ∑ p, ∑ q, |B p q| / v {p.1, q.1} := ⟨_, rfl⟩
  have hr_le : ∀ p q, |B p q| / v {p.1, q.1} ≤ t := by
    intro p q
    have h1 : |B p q| / v {p.1, q.1} ≤ ∑ q', |B p q'| / v {p.1, q'.1} :=
      Finset.single_le_sum (f := fun q' => |B p q'| / v {p.1, q'.1})
        (fun q' _ => div_nonneg (abs_nonneg _) (hv0 _)) (Finset.mem_univ q)
    have h2 : ∑ q', |B p q'| / v {p.1, q'.1} ≤ t := by
      rw [htdef]
      exact Finset.single_le_sum (f := fun p' => ∑ q', |B p' q'| / v {p'.1, q'.1})
        (fun p' _ => Finset.sum_nonneg fun q' _ => div_nonneg (abs_nonneg _) (hv0 _))
        (Finset.mem_univ p)
    exact h1.trans h2
  have ht0 : 0 ≤ t := by
    rw [htdef]
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => div_nonneg (abs_nonneg _) (hv0 _)
  have hBt : ∀ p q, |B p q| ≤ t * v {p.1, q.1} := by
    intro p q
    have := hr_le p q
    rwa [div_le_iff₀ (hvpos _ _)] at this
  have hRB : ∀ m q, |(R * B) m q| ≤ N' * (ε * K * t) * v {m.1, q.1} := by
    intro m q
    rw [Matrix.mul_apply]
    have hterm : ∀ k : ι × κ, |R m k * B k q| ≤ ε * K * t * v {m.1, q.1} := by
      intro k
      rw [abs_mul]
      calc |R m k| * |B k q| ≤ (ε * v {m.1, k.1}) * (t * v {k.1, q.1}) :=
            mul_le_mul (hRb m k) (hBt k q) (abs_nonneg _) (mul_nonneg hε0.le (hv0 _))
        _ = ε * t * (v {m.1, k.1} * v {k.1, q.1}) := by ring
        _ ≤ ε * t * (K * v {m.1, q.1}) :=
            mul_le_mul_of_nonneg_left (hsub m.1 k.1 q.1) (mul_nonneg hε0.le ht0)
        _ = ε * K * t * v {m.1, q.1} := by ring
    calc |∑ k, R m k * B k q| ≤ ∑ k, |R m k * B k q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : ι × κ, ε * K * t * v {m.1, q.1} := Finset.sum_le_sum fun k _ => hterm k
      _ = N' * (ε * K * t) * v {m.1, q.1} := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN']; ring
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = cκ * (K * (N' * (ε * K))) := ⟨_, rfl⟩
  have hBentry : ∀ p q, |B p q| ≤ (if p.1 = q.1 then K else 0)
      + C1 * t * v {p.1, q.1} := by
    intro p q
    have hBq : B p q = G p q - ∑ m, G p m * (R * B) m q := by
      calc B p q = (G - G * (R * B)) p q := by rw [← hBeq]
        _ = G p q - ∑ m, G p m * (R * B) m q := by rw [Matrix.sub_apply, Matrix.mul_apply]
    rw [hBq]
    refine (abs_sub _ _).trans ?_
    have hsum := sgq6_block_sum p K hK (fun m => G p m) (fun m => (R * B) m q)
      (N' * (ε * K * t) * v {p.1, q.1}) (fun m => hGb p m)
      (fun m hm => by have h := hRB m q; rw [← hm] at h; exact h)
    have hcu : (Fintype.card κ : ℝ) = cκ := hcκ.symm
    calc |G p q| + |∑ m, G p m * (R * B) m q|
        ≤ (if p.1 = q.1 then K else 0)
          + (Fintype.card κ : ℝ) * (K * (N' * (ε * K * t) * v {p.1, q.1})) :=
          add_le_add (hGb p q) hsum
      _ = (if p.1 = q.1 then K else 0) + C1 * t * v {p.1, q.1} := by
          rw [hcu, hC1]; ring
  have hratio : ∀ p q, |B p q| ≤ (K + C1 * t) * v {p.1, q.1} := by
    intro p q
    have h := hBentry p q
    have hKv : 0 ≤ K * v {p.1, q.1} := mul_nonneg hK (hv0 _)
    by_cases h1 : p.1 = q.1
    · rw [if_pos h1] at h
      have hv1' : v {p.1, q.1} = 1 := by
        rw [h1, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
        exact hv1 _
      rw [hv1'] at h ⊢
      linarith
    · rw [if_neg h1] at h
      nlinarith
  have hsumt : t ≤ N' * N' * (K + C1 * t) := by
    calc t = ∑ p, ∑ q, |B p q| / v {p.1, q.1} := htdef
      _ ≤ ∑ _p : ι × κ, ∑ _q : ι × κ, (K + C1 * t) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          rw [div_le_iff₀ (hvpos _ _)]
          exact hratio p q
      _ = N' * N' * (K + C1 * t) := by
          rw [hN']; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hC1N : N' * N' * C1 ≤ 1 / 2 := by
    have e1 : N' * N' * C1 = (cκ * K ^ 2 * N' ^ 3) * ε := by rw [hC1]; ring
    rw [e1]
    have e2 : θ * ε = 1 / 2 := by linarith [hεθ, mul_comm ε θ]
    calc (cκ * K ^ 2 * N' ^ 3) * ε ≤ θ * ε := mul_le_mul_of_nonneg_right hkey2 hε0.le
      _ = 1 / 2 := e2
  have h9 : N' * N' * C1 * t ≤ 1 / 2 * t := mul_le_mul_of_nonneg_right hC1N ht0
  have htC : t ≤ 2 * N' ^ 2 * K := by nlinarith
  intro i j
  calc |B i j| ≤ t * v {i.1, j.1} := hBt i j
    _ ≤ (2 * N' ^ 2 * K) * v {i.1, j.1} := mul_le_mul_of_nonneg_right htC (hv0 _)

end RieszChaos.ProofsB
