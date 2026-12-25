module

public import ChaosF.Section3.Proofs.CpPreA
public import ChaosF.Section3.Proofs.CpLim
public import ChaosF.Section3.WorkUnif

/-! # Part F, Section 3: pointwise and finite-sum lemmas for the signed estimate (FILE CpPreC, prefix `cp_`)

Lemmas p3 (Hessian transport, pointwise in time), p4 (Hessian jumps, with the clamp of the slab
functions to `[0,t]`), p5 (pair term of the balance), and finite-sum helpers used by `cp_pre`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- At most one slab is active at each time (the slabs have disjoint interiors). -/
theorem cp_active_card_le_one {ε U w : ℝ} {M : Finset ℕ} {σ σ' a : ℕ → ℝ}
    (hS : cp_Slabs ε U w M σ σ' a) (u : ℝ) :
    (M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro m hm m' hm'
  rw [Finset.mem_filter] at hm hm'
  by_contra hne
  obtain ⟨ha1, ha2⟩ := hm.2
  obtain ⟨hb1, hb2⟩ := hm'.2
  have h1 : max (σ m) (σ m') ≤ u := max_le ha1 hb1
  have h2 : u < min (σ' m) (σ' m') := lt_min ha2 hb2
  have hlt := lt_of_le_of_lt h1 h2
  have hmid1 : max (σ m) (σ m') < (max (σ m) (σ m') + min (σ' m) (σ' m')) / 2 := by linarith
  have hmid2 : (max (σ m) (σ m') + min (σ' m) (σ' m')) / 2 < min (σ' m) (σ' m') := by linarith
  have hA : (max (σ m) (σ m') + min (σ' m) (σ' m')) / 2 ∈ Ioo (σ m) (σ' m) :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hmid1, lt_of_lt_of_le hmid2 (min_le_left _ _)⟩
  have hB : (max (σ m) (σ m') + min (σ' m) (σ' m')) / 2 ∈ Ioo (σ m') (σ' m') :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hmid1, lt_of_lt_of_le hmid2 (min_le_right _ _)⟩
  exact Set.disjoint_left.mp (hS.disj m hm.1 m' hm'.1 hne) hA hB

/-- (p3) The Hessian transport `‖D H_g‖` at one phase point, in the form used by `cp_pre`. -/
theorem cp_p3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s Vb Λ R2 L : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v : Pos),
    cp_Slabs ε U w M σ σ' a → 0 ≤ Vb → 1 ≤ Λ → 1 + Real.log (1 + R2 / ε) ≤ Λ → L ^ 2 * w ≤ U / 16 →
    (∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u) u) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e u) u) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖x - X m e u‖ ≤ R2) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖Vd m e u‖ ≤ Vb) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖Xd m e u - V m e u‖ ≤ U) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖w • (mx_pt e).2 - V m e u‖ ≤ 8 * U) →
    ‖Work.DHg (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) u x v‖ ≤
      C * Λ * (cp_Qp ε s w M σ σ' a 𝒞 X u x v + s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
        (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / ε))) / w ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := cp_t5
  refine ⟨C, hC0, fun ε U w s Vb Λ R2 L M σ σ' a 𝒞 X V Xd Vd u x v hS hVb hΛ hlog hL hu hXd hVd
    hx hVb' hXV hwV => ?_⟩
  obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
  have h := hC ε U w s Vb Λ R2 L M σ σ' a 𝒞 X V (fun m e => Xd m e u) (fun m e => Vd m e u) u x v
    hS hVb hΛ hlog hL hu hXd hVd hx hVb' hXV hwV
  have hcard : ((M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card : ℝ) ≤ 1 := by
    exact_mod_cast cp_active_card_le_one hS u
  have hsum : ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
      ((a m)⁻¹ / (U * w ^ 2) + Vb / (U ^ 2 * w ^ 2) + Real.exp (-L ^ 2 / 8) / (ε * w ^ 2)) =
      (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2) +
        ((M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card : ℝ) *
          (Vb / (U ^ 2 * w ^ 2) + Real.exp (-L ^ 2 / 8) / (ε * w ^ 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hc0 : 0 ≤ (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / ε) / w ^ 2 :=
    div_nonneg (add_nonneg (div_nonneg hVb (sq_nonneg _)) (div_nonneg (Real.exp_pos _).le hε.le))
      (sq_nonneg _)
  have hmain : ((M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card : ℝ) *
      ((Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / ε) / w ^ 2) ≤ (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / ε) / w ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hcard hc0]
  have hin : cp_Qp ε s w M σ σ' a 𝒞 X u x v / w ^ 2 + s ^ 2 *
      ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2) +
        ((M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card : ℝ) *
          (Vb / (U ^ 2 * w ^ 2) + Real.exp (-L ^ 2 / 8) / (ε * w ^ 2))) ≤
      (cp_Qp ε s w M σ σ' a 𝒞 X u x v + s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
        (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / ε))) / w ^ 2 := by
    have hm2 := mul_le_mul_of_nonneg_left hmain (sq_nonneg s)
    calc _ = cp_Qp ε s w M σ σ' a 𝒞 X u x v / w ^ 2 +
          s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) +
          s ^ 2 * (((M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card : ℝ) *
            ((Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / ε) / w ^ 2)) := by ring
      _ ≤ cp_Qp ε s w M σ σ' a 𝒞 X u x v / w ^ 2 +
          s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) +
          s ^ 2 * ((Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / ε) / w ^ 2) := by linarith
      _ = (cp_Qp ε s w M σ σ' a 𝒞 X u x v + s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
        (a m)⁻¹) / U + (Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / ε))) / w ^ 2 := by ring
  have hCΛ : 0 ≤ C * Λ := mul_nonneg hC0 (by linarith)
  rw [hsum] at h
  exact h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hin hCΛ) (by ring))

/-- The test function `cp_g` depends only on the slab data on `[0,t]`: clamping the paths to
`[0,t]` does not change it (the slabs lie in `[0,t]`). -/
theorem cp_g_clamp (ε U s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (t : ℝ) (ht : 0 ≤ t) (hσ : ∀ m ∈ M, 0 ≤ σ m ∧ σ' m ≤ t) :
    (fun (u : ℝ) (p : Pos × Pos) => cp_g ε U s w M σ σ' a 𝒞 (fun m e u => X m e (max 0 (min t u)))
        (fun m e u => V m e (max 0 (min t u))) u p.1 p.2) =
      (fun (u : ℝ) (p : Pos × Pos) => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) := by
  funext u p
  unfold cp_g
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_filter] at hm
  obtain ⟨hmM, hu1, hu2⟩ : m ∈ M ∧ σ m ≤ u ∧ u < σ' m := ⟨hm.1, hm.2.1, hm.2.2⟩
  have h0 : 0 ≤ σ m := (hσ m hmM).1
  have ht' : σ' m ≤ t := (hσ m hmM).2
  have hut : u ≤ t := by linarith
  have hc : max 0 (min t u) = u := by
    rw [min_eq_right hut, max_eq_right (by linarith)]
  simp only [hc]

/-- (p4) The Hessian jump of `cp_g` at `τ`: bounded by `C Λ s²/(U w²)`, and zero off the slab
endpoints. The slab functions are clamped to `[0,t]`, outside of which `cp_g` vanishes. -/
theorem cp_p4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w s t R Λ τ : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (x v : Pos),
    cp_Slabs ε U w M σ σ' a → 0 ≤ t → (∀ m ∈ M, 0 ≤ σ m ∧ σ' m ≤ t) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, Continuous (X m e) ∧ Continuous (V m e)) →
    (∀ u ∈ Icc 0 t, ∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖X m e u‖ ≤ R) → 1 + Real.log (2 + 2 * R / ε) ≤ Λ → ‖x‖ ≤ R →
    ‖Work.jump (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) τ x v‖ ≤ C * Λ * s ^ 2 / (U * w ^ 2) ∧
      (τ ∉ M.image σ ∪ M.image σ' →
        Work.jump (fun u p => cp_g ε U s w M σ σ' a 𝒞 X V u p.1 p.2) τ x v = 0) := by
  obtain ⟨C, hC0, hC⟩ := cp_jump_pos
  refine ⟨C, hC0, fun ε U w s t R Λ τ M σ σ' a 𝒞 X V x v hS ht hσ hXV hXb hΛ hx => ?_⟩
  have hc : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ContinuousAt (fun u => X m e (max 0 (min t u))) τ ∧
      ContinuousAt (fun u => V m e (max 0 (min t u))) τ := by
    intro m hm e he
    have hm' := hXV m hm e he
    have hcont : Continuous (fun u : ℝ => max 0 (min t u)) := by fun_prop
    exact ⟨(hm'.1.comp hcont).continuousAt, (hm'.2.comp hcont).continuousAt⟩
  have hXb' : ∀ u : ℝ, ∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖X m e (max 0 (min t u))‖ ≤ R := by
    intro u m hm e he
    exact hXb _ ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩ m hm e he
  obtain ⟨h1, h2⟩ := hC ε U w s M σ σ' a 𝒞 (fun m e u => X m e (max 0 (min t u)))
    (fun m e u => V m e (max 0 (min t u))) R Λ τ x v hS hc hXb' hΛ hx
  have hG := cp_g_clamp ε U s w M σ σ' a 𝒞 X V t ht hσ
  have hJ := congrArg (fun g => Work.jump g τ x v) hG
  rw [hJ] at h1 h2
  exact ⟨h1, h2⟩

/-- (p5) The pair term of the balance: `|x_i - x_j| · pairF ≤ C (sq²/w²) μ(|x|/ε) (Q + sq² (AA/U + c₀))`. -/
theorem cp_p5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ (N : ℕ) (ε : ℝ), 0 < ε →
    ∀ (Z : Config N) (i j : Fin N) (sq w U Q AA c0 : ℝ), sq ^ 2 = charge N / ε → 0 < w → w ≤ U →
    0 < U → 0 ≤ Q → 0 ≤ AA → 0 ≤ c0 →
    ‖(Z i).1 - (Z j).1‖ * Sparse.pairF ζ ε Z i j * (Q / (U * w) + sq ^ 2 * AA / (U * w ^ 2)) ≤
      C * (sq ^ 2 / w ^ 2) * Sparse.mu (‖(Z i).1 - (Z j).1‖ / ε) * (Q + sq ^ 2 * (AA / U + c0)) := by
  obtain ⟨C, hC0, hC⟩ := cp_pre_pair
  refine ⟨C, hC0, fun ζ hζ N ε hε Z i j sq w U Q AA c0 hsq hw hwU hU hQ hAA hc0 => ?_⟩
  have hp := hC ζ hζ N ε hε ((Z i).1 - (Z j).1)
  have hpF : ‖(Z i).1 - (Z j).1‖ * Sparse.pairF ζ ε Z i j ≤ C * sq ^ 2 * Sparse.mu (‖(Z i).1 - (Z j).1‖ / ε) := by
    unfold Sparse.pairF
    rw [hsq]
    exact hp
  have hmu : 0 ≤ Sparse.mu (‖(Z i).1 - (Z j).1‖ / ε) := by
    unfold Sparse.mu
    have : 0 ≤ ‖(Z i).1 - (Z j).1‖ / ε := div_nonneg (norm_nonneg _) hε.le
    exact inv_nonneg.mpr (by linarith)
  have hR0 : 0 ≤ Q / (U * w) + sq ^ 2 * AA / (U * w ^ 2) := by
    have : 0 ≤ U * w := by nlinarith
    have : 0 ≤ U * w ^ 2 := by nlinarith
    positivity
  have hR : Q / (U * w) + sq ^ 2 * AA / (U * w ^ 2) ≤ (Q + sq ^ 2 * (AA / U + c0)) / w ^ 2 := by
    have h1 : Q / (U * w) ≤ Q / w ^ 2 := by
      apply div_le_div_of_nonneg_left hQ (by positivity)
      nlinarith
    have h2 : sq ^ 2 * AA / (U * w ^ 2) = sq ^ 2 * (AA / U) / w ^ 2 := by ring
    have h3 : (Q + sq ^ 2 * (AA / U + c0)) / w ^ 2 =
        Q / w ^ 2 + sq ^ 2 * (AA / U) / w ^ 2 + sq ^ 2 * c0 / w ^ 2 := by ring
    have h4 : 0 ≤ sq ^ 2 * c0 / w ^ 2 := by positivity
    rw [h2, h3]
    linarith
  have h5 : sq ^ 2 * (Q / (U * w) + sq ^ 2 * AA / (U * w ^ 2)) ≤
      (sq ^ 2 / w ^ 2) * (Q + sq ^ 2 * (AA / U + c0)) := by
    have := mul_le_mul_of_nonneg_left hR (sq_nonneg sq)
    calc sq ^ 2 * (Q / (U * w) + sq ^ 2 * AA / (U * w ^ 2))
        ≤ sq ^ 2 * ((Q + sq ^ 2 * (AA / U + c0)) / w ^ 2) := this
      _ = (sq ^ 2 / w ^ 2) * (Q + sq ^ 2 * (AA / U + c0)) := by ring
  calc ‖(Z i).1 - (Z j).1‖ * Sparse.pairF ζ ε Z i j * (Q / (U * w) + sq ^ 2 * AA / (U * w ^ 2))
      ≤ C * sq ^ 2 * Sparse.mu (‖(Z i).1 - (Z j).1‖ / ε) * (Q / (U * w) + sq ^ 2 * AA / (U * w ^ 2)) :=
        mul_le_mul_of_nonneg_right hpF hR0
    _ = (C * Sparse.mu (‖(Z i).1 - (Z j).1‖ / ε)) * (sq ^ 2 * (Q / (U * w) + sq ^ 2 * AA / (U * w ^ 2))) := by ring
    _ ≤ (C * Sparse.mu (‖(Z i).1 - (Z j).1‖ / ε)) * ((sq ^ 2 / w ^ 2) * (Q + sq ^ 2 * (AA / U + c0))) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg hC0 hmu)
    _ = C * (sq ^ 2 / w ^ 2) * Sparse.mu (‖(Z i).1 - (Z j).1‖ / ε) * (Q + sq ^ 2 * (AA / U + c0)) := by ring

/-- The velocity-Hessian transport term is nonnegative: `cp_Qp ≥ 0`. -/
theorem cp_Qp_nonneg {ε s w : ℝ} {M : Finset ℕ} {σ σ' a : ℕ → ℝ} {𝒞 : ℕ → Finset cp_Lat}
    {X : ℕ → cp_Lat → ℝ → Pos} (hε : 0 < ε) (u : ℝ) (x v : Pos) :
    0 ≤ cp_Qp ε s w M σ σ' a 𝒞 X u x v := by
  unfold cp_Qp
  refine mul_nonneg (sq_nonneg s) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun e _ =>
    div_nonneg ?_ (add_nonneg hε.le (norm_nonneg _)))
  unfold cp_be
  exact (mx_be_pos _).le

/-- Exchange of the two indices of a symmetric kernel over `S \ {i}`. -/
theorem cp_sum_erase_swap {N : ℕ} (S : Finset (Fin N)) (K : Fin N → Fin N → ℝ)
    (hK : ∀ i l, K i l = K l i) (f : Fin N → ℝ) :
    ∑ i ∈ S, ∑ l ∈ S.erase i, K i l * f l = ∑ i ∈ S, ∑ l ∈ S.erase i, K i l * f i := by
  have h1 : ∑ i ∈ S, ∑ l ∈ S.erase i, K i l * f l = ∑ l ∈ S, ∑ i ∈ S.erase l, K i l * f l := by
    apply Finset.sum_comm'
    intro x y
    simp only [Finset.mem_erase, ne_comm]
    tauto
  rw [h1]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  rw [hK i l]

/-- The time integral of a function bounded by a nonnegative integrable one. -/
theorem cp_int_mono (f g : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (J : Finset ℝ)
    (hg : IntervalIntegrable g volume 0 t) (hg0 : ∀ u, 0 ≤ g u)
    (h : ∀ u ∈ Ioo 0 t, u ∉ J → f u ≤ g u) :
    ∫ u in (0 : ℝ)..t, f u ≤ ∫ u in (0 : ℝ)..t, g u := by
  by_cases hf : IntervalIntegrable f volume 0 t
  · have hT : (((insert 0 (insert t J) : Finset ℝ)) : Set ℝ).Countable :=
      (insert 0 (insert t J) : Finset ℝ).countable_toSet
    have hae := hT.ae_notMem volume
    have hmono : f ≤ᵐ[volume.restrict (Icc 0 t)] g := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae] with u hu hu'
      have hu0 : u ≠ 0 := fun h0 => hu (by simp [h0])
      have hut : u ≠ t := fun h0 => hu (by simp [h0])
      have hJ : u ∉ J := fun h0 => hu (by simp [h0])
      exact h u ⟨lt_of_le_of_ne hu'.1 (Ne.symm hu0), lt_of_le_of_ne hu'.2 hut⟩ hJ
    exact intervalIntegral.integral_mono_ae_restrict ht hf hg hmono
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg ht (fun u _ => hg0 u)

end ChaosF.Proofs
