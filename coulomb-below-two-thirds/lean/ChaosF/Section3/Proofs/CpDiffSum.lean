module

public import ChaosF.Section3.Proofs.CpDiff

/-! # Part F, Section 3: the x-Lipschitz bound of the velocity derivative of `cp_g`, summed over
the boxes (FILE CpDiffSum, prefix `cp_`, theorem `cp_t6`)

Summing `cp_t6_term` over the boxes `e ∈ 𝒞 m` of the active slabs `m` (those with
`u ∈ [σ m, σ' m)`): the weight at `x` gives `cp_Qp / (U w)`, and the weights at `x` and `x'` are
bounded by `mx_be_pack` on each slab, which gives the term `s² Σ_m (a m)⁻¹ / (U w²)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- One box term of `cp_g(x) − cp_g(x')` in the velocity, without the factor `s²`. -/
noncomputable def cp_Dt (ε U a w σ u : ℝ) (e : cp_Lat) (x x' X V' v : Pos) : ℝ :=
  cp_be a w σ u e x v * inner ℝ (mx_G ε (x - X)) (mx_J U (v - V'))
    - cp_be a w σ u e x' v * inner ℝ (mx_G ε (x' - X)) (mx_J U (v - V'))

lemma cp_Dt_smooth {ε U : ℝ} (hU : U ≠ 0) (a w σ u : ℝ) (e : cp_Lat) (x x' X V' : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => cp_Dt ε U a w σ u e x x' X V' v) := by
  unfold cp_Dt
  exact ((cp_be_contDiff a w σ u e x).mul (cp_inner_contDiff hU _ _)).sub
    ((cp_be_contDiff a w σ u e x').mul (cp_inner_contDiff hU _ _))

lemma cp_g_contDiff {ε U s w : ℝ} (hU : U ≠ 0) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u x v) := by
  unfold cp_g
  exact contDiff_const.mul (ContDiff.sum fun m _ => ContDiff.sum fun e _ =>
    (cp_be_contDiff _ _ _ _ _ _).mul (cp_inner_contDiff hU _ _))

/-- The first derivative of a finite sum of smooth scalar functions on `Pos`. -/
lemma cp_iterSum {ι : Type*} (S : Finset ι) (f : ι → Pos → ℝ)
    (hf : ∀ j ∈ S, ContDiff ℝ (⊤ : ℕ∞) (f j)) (y : Pos) :
    iteratedFDeriv ℝ 1 (fun v => ∑ j ∈ S, f j v) y = ∑ j ∈ S, iteratedFDeriv ℝ 1 (f j) y := by
  have h := iteratedFDeriv_sum (𝕜 := ℝ) (u := S) (i := 1) (f := f)
    (fun j hj => (hf j hj).of_le (by exact_mod_cast le_top))
  simpa using congrFun h y

/-- The velocity derivative of `cp_g` at `x` minus that at `x'`, summed over the boxes of the
active slabs, is Lipschitz in `x`. -/
theorem cp_t6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (u R2 Λ : ℝ) (x x' v : Pos),
    cp_Slabs ε U w M σ σ' a → 1 ≤ Λ → 1 + Real.log (2 + 2 * R2 / ε) ≤ Λ →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖x - X m e u‖ ≤ R2) → (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖x' - X m e u‖ ≤ R2) →
    ‖iteratedFDeriv ℝ 1 (cp_g ε U s w M σ σ' a 𝒞 X V u x) v -
        iteratedFDeriv ℝ 1 (cp_g ε U s w M σ σ' a 𝒞 X V u x') v‖ ≤
      C * Λ * ‖x - x'‖ * (cp_Qp ε s w M σ σ' a 𝒞 X u x v / (U * w) +
        s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹ / (U * w ^ 2)) := by
  obtain ⟨C1, hC10, hC1⟩ := cp_t6_term
  obtain ⟨Cpk, hCpk⟩ := mx_be_pack
  have hCp0 : 0 ≤ max Cpk 0 := le_max_right _ _
  refine ⟨C1 * (2 * max Cpk 0 + 1), mul_nonneg hC10 (by linarith), ?_⟩
  intro ε U s w M σ σ' a 𝒞 X V u R2 Λ x x' v hS hΛ1 hΛ hX hX'
  obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
  have hUne : U ≠ 0 := hU.ne'
  -- the active slabs
  have hact : ∀ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
      m ∈ M ∧ 0 < a m ∧ 0 ≤ u - σ m ∧ u - σ m ≤ a m := by
    intro m hm
    obtain ⟨hmM, hu⟩ := Finset.mem_filter.1 hm
    obtain ⟨h1, h2, h3⟩ := hS.slab m hmM
    exact ⟨hmM, h3, by linarith [hu.1], by linarith [hu.2]⟩
  -- the packing of one slab, at any position
  have hpk0 : ∀ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∀ x0 : Pos,
      ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x0 v ≤ max Cpk 0 := by
    intro m _ x0
    have h := hCpk (cp_P (a m) w (σ m) u v + ((a m * w)⁻¹ • x0, (0 : Pos))) (𝒞 m)
    have e1 : ∀ e : cp_Lat, cp_be (a m) w (σ m) u e x0 v
        = mx_be ((cp_P (a m) w (σ m) u v + ((a m * w)⁻¹ • x0, (0 : Pos))) - mx_pt e) := by
      intro e
      rw [cp_be_eq]
      congr 1
      unfold cp_c
      abel
    simp only [e1]
    exact h.trans (le_max_left _ _)
  -- the difference of `cp_g` as a sum of box terms
  have hkey : iteratedFDeriv ℝ 1 (cp_g ε U s w M σ σ' a 𝒞 X V u x) v -
      iteratedFDeriv ℝ 1 (cp_g ε U s w M σ σ' a 𝒞 X V u x') v =
      iteratedFDeriv ℝ 1 (fun v => s ^ 2 • ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)),
        ∑ e ∈ 𝒞 m, cp_Dt ε U (a m) w (σ m) u e x x' (X m e u) (V m e u) v) v := by
    have hsx := (cp_g_contDiff (M := M) (𝒞 := 𝒞) (X := X) (V := V) (σ := σ) (σ' := σ') (a := a)
      (u := u) hUne x (ε := ε) (s := s) (w := w)).contDiffAt (x := v)
    have hsx' := (cp_g_contDiff (M := M) (𝒞 := 𝒞) (X := X) (V := V) (σ := σ) (σ' := σ') (a := a)
      (u := u) hUne x' (ε := ε) (s := s) (w := w)).contDiffAt (x := v)
    rw [← iteratedFDeriv_sub_apply (hsx.of_le (by exact_mod_cast le_top))
      (hsx'.of_le (by exact_mod_cast le_top))]
    congr 1
    funext y
    simp only [Pi.sub_apply, cp_g, cp_Dt, smul_eq_mul, Finset.sum_sub_distrib, mul_sub,
      Finset.mul_sum]
  set Mu := M.filter (fun m => u ∈ Ico (σ m) (σ' m)) with hMu
  have hΦD : iteratedFDeriv ℝ 1 (fun v => ∑ m ∈ Mu, ∑ e ∈ 𝒞 m,
      cp_Dt ε U (a m) w (σ m) u e x x' (X m e u) (V m e u) v) v =
      ∑ m ∈ Mu, ∑ e ∈ 𝒞 m,
        iteratedFDeriv ℝ 1 (fun v => cp_Dt ε U (a m) w (σ m) u e x x' (X m e u) (V m e u) v) v := by
    rw [cp_iterSum Mu (fun m v => ∑ e ∈ 𝒞 m, cp_Dt ε U (a m) w (σ m) u e x x' (X m e u) (V m e u) v)
      (fun m _ => ContDiff.sum fun e _ => cp_Dt_smooth hUne _ _ _ _ _ _ _ _ _) v]
    exact Finset.sum_congr rfl fun m _ => cp_iterSum (𝒞 m)
      (fun e v => cp_Dt ε U (a m) w (σ m) u e x x' (X m e u) (V m e u) v)
      (fun e _ => cp_Dt_smooth hUne _ _ _ _ _ _ _ _ _) v
  set A : ℕ → cp_Lat → ℝ := fun m e =>
    cp_be (a m) w (σ m) u e x v / ((ε + ‖x - X m e u‖) * (U * w)) with hA
  set B : ℕ → cp_Lat → ℝ := fun m e =>
    (cp_be (a m) w (σ m) u e x v + cp_be (a m) w (σ m) u e x' v) / (a m * U * w ^ 2) with hB
  have hD : ‖∑ m ∈ Mu, ∑ e ∈ 𝒞 m,
      iteratedFDeriv ℝ 1 (fun v => cp_Dt ε U (a m) w (σ m) u e x x' (X m e u) (V m e u) v) v‖ ≤
      ∑ m ∈ Mu, ∑ e ∈ 𝒞 m, C1 * Λ * ‖x - x'‖ * (A m e + B m e) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun e he => ?_))
    obtain ⟨hmM, ha, h0, h1⟩ := hact m hm
    exact hC1 ε U w (a m) (σ m) u R2 Λ e x x' (X m e u) (V m e u) v hε ha hw hwU h0 h1 hΛ
      (hX m hmM e he) (hX' m hmM e he)
  have hsplit : ∑ m ∈ Mu, ∑ e ∈ 𝒞 m, C1 * Λ * ‖x - x'‖ * (A m e + B m e) =
      C1 * Λ * ‖x - x'‖ * (∑ m ∈ Mu, ∑ e ∈ 𝒞 m, A m e + ∑ m ∈ Mu, ∑ e ∈ 𝒞 m, B m e) := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  -- the weight at `x` gives `cp_Qp / (U w)`
  have hQnn : 0 ≤ cp_Qp ε s w M σ σ' a 𝒞 X u x v := by
    unfold cp_Qp
    exact mul_nonneg (sq_nonneg s) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun e _ =>
      div_nonneg (by rw [cp_be_eq]; exact (mx_be_pos _).le) (by linarith [norm_nonneg (x - X m e u)]))
  have hQ0 : 0 ≤ cp_Qp ε s w M σ σ' a 𝒞 X u x v / (U * w) :=
    div_nonneg hQnn (mul_pos hU hw).le
  have hQA : s ^ 2 * ∑ m ∈ Mu, ∑ e ∈ 𝒞 m, A m e = cp_Qp ε s w M σ σ' a 𝒞 X u x v / (U * w) := by
    unfold cp_Qp
    simp only [hA, div_eq_mul_inv, mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e _ => by ring
  -- the weights at `x` and `x'` are bounded by the packing of each slab
  have hBm : ∀ m ∈ Mu, ∑ e ∈ 𝒞 m, B m e ≤ 2 * max Cpk 0 * ((a m)⁻¹ / (U * w ^ 2)) := by
    intro m hm
    obtain ⟨_, ha, _, _⟩ := hact m hm
    calc ∑ e ∈ 𝒞 m, B m e = (∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v
          + ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x' v) / (a m * U * w ^ 2) := by
          simp only [hB]; rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (2 * max Cpk 0) / (a m * U * w ^ 2) :=
          div_le_div_of_nonneg_right (by linarith [hpk0 m hm x, hpk0 m hm x'])
            (mul_pos (mul_pos ha hU) (pow_pos hw 2)).le
      _ = 2 * max Cpk 0 * ((a m)⁻¹ / (U * w ^ 2)) := by ring
  have hSB : ∑ m ∈ Mu, ∑ e ∈ 𝒞 m, B m e ≤
      2 * max Cpk 0 * ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hBm
  have hK0 : 0 ≤ ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2) :=
    Finset.sum_nonneg fun m hm => div_nonneg (inv_nonneg.2 (hact m hm).2.1.le)
      (mul_pos hU (pow_pos hw 2)).le
  have hineq : cp_Qp ε s w M σ σ' a 𝒞 X u x v / (U * w)
      + 2 * max Cpk 0 * (s ^ 2 * ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2))
      ≤ (2 * max Cpk 0 + 1) * (cp_Qp ε s w M σ σ' a 𝒞 X u x v / (U * w)
        + s ^ 2 * ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2)) := by
    have hK : 0 ≤ s ^ 2 * ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2) :=
      mul_nonneg (sq_nonneg s) hK0
    nlinarith [mul_nonneg hCp0 hQ0]
  have hnn : 0 ≤ C1 * Λ * ‖x - x'‖ := mul_nonneg (mul_nonneg hC10 (by linarith)) (norm_nonneg _)
  have hsm : ContDiffAt ℝ 1 (fun v => ∑ m ∈ Mu, ∑ e ∈ 𝒞 m,
      cp_Dt ε U (a m) w (σ m) u e x x' (X m e u) (V m e u) v) v :=
    (ContDiff.sum fun m _ => ContDiff.sum fun e _ =>
      cp_Dt_smooth hUne _ _ _ _ _ _ _ _ _).contDiffAt.of_le (by exact_mod_cast le_top)
  calc ‖iteratedFDeriv ℝ 1 (cp_g ε U s w M σ σ' a 𝒞 X V u x) v -
        iteratedFDeriv ℝ 1 (cp_g ε U s w M σ σ' a 𝒞 X V u x') v‖
      = s ^ 2 * ‖∑ m ∈ Mu, ∑ e ∈ 𝒞 m,
          iteratedFDeriv ℝ 1 (fun v => cp_Dt ε U (a m) w (σ m) u e x x' (X m e u) (V m e u) v) v‖ := by
        rw [hkey, iteratedFDeriv_const_smul_apply' (a := s ^ 2) hsm, norm_smul,
          Real.norm_of_nonneg (sq_nonneg s), hΦD]
    _ ≤ s ^ 2 * (C1 * Λ * ‖x - x'‖ * (∑ m ∈ Mu, ∑ e ∈ 𝒞 m, A m e
          + ∑ m ∈ Mu, ∑ e ∈ 𝒞 m, B m e)) :=
        mul_le_mul_of_nonneg_left (hD.trans (le_of_eq hsplit)) (sq_nonneg s)
    _ = C1 * Λ * ‖x - x'‖ * (s ^ 2 * ∑ m ∈ Mu, ∑ e ∈ 𝒞 m, A m e
          + s ^ 2 * ∑ m ∈ Mu, ∑ e ∈ 𝒞 m, B m e) := by ring
    _ ≤ C1 * Λ * ‖x - x'‖ * (cp_Qp ε s w M σ σ' a 𝒞 X u x v / (U * w)
          + 2 * max Cpk 0 * (s ^ 2 * ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq hQA) ?_) hnn
        calc s ^ 2 * ∑ m ∈ Mu, ∑ e ∈ 𝒞 m, B m e
            ≤ s ^ 2 * (2 * max Cpk 0 * ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2)) :=
              mul_le_mul_of_nonneg_left hSB (sq_nonneg s)
          _ = 2 * max Cpk 0 * (s ^ 2 * ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2)) := by ring
    _ ≤ C1 * Λ * ‖x - x'‖ * ((2 * max Cpk 0 + 1) * (cp_Qp ε s w M σ σ' a 𝒞 X u x v / (U * w)
          + s ^ 2 * ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2))) :=
        mul_le_mul_of_nonneg_left hineq hnn
    _ = C1 * (2 * max Cpk 0 + 1) * Λ * ‖x - x'‖ * (cp_Qp ε s w M σ σ' a 𝒞 X u x v / (U * w)
          + s ^ 2 * ∑ m ∈ Mu, (a m)⁻¹ / (U * w ^ 2)) := by ring

end ChaosF.Proofs
