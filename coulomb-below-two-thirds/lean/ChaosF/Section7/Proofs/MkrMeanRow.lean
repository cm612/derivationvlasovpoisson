module

public import ChaosF.Section7.Proofs.MkrMeanSymbol

/-! The normalized integrand of the row `L_{ik}`: value differences and jets. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric ChaosF.Proofs
open CoulombCutoff (Pos)
open scoped ContDiff

variable (φ : ℝ → ℝ)

/-- The part independent of the velocity. -/
noncomputable def mkr_S1 (a : ℝ) (y : Pos) : ℝ := (mkr_jb y)⁻¹ ^ 3 + mkr_phi φ a y * (mkr_jb y)⁻¹ ^ 2
/-- The coefficient of the velocity cutoff. -/
noncomputable def mkr_U (a b : ℝ) (y : Pos) : ℝ := (1 - mkr_phi φ a y) * mkr_phi φ b y * (mkr_jb y)⁻¹ ^ 2
/-- The row integrand in units `R`. -/
noncomputable def mkr_G (a b : ℝ) (y w : Pos) : ℝ := mkr_S1 φ a y + mkr_U φ a b y * mkr_phi φ 1 w

theorem mkr_G_ge (h : MkrCut φ) (a b : ℝ) (y w : Pos) : (mkr_jb y)⁻¹ ^ 3 ≤ mkr_G φ a b y w := by
  have hj := (mkr_jbi_pos y).le
  unfold mkr_G mkr_S1 mkr_U mkr_phi
  have h1 := h.range ‖a⁻¹ • y‖
  have h2 := h.range ‖b⁻¹ • y‖
  have h3 := h.range ‖(1 : ℝ)⁻¹ • w‖
  have h4 : 0 ≤ (1 - φ ‖a⁻¹ • y‖) * φ ‖b⁻¹ • y‖ * (mkr_jb y)⁻¹ ^ 2 * φ ‖(1 : ℝ)⁻¹ • w‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) h2.1) (pow_nonneg hj _)) h3.1
  have h5 := mul_nonneg h1.1 (pow_nonneg hj 2)
  linarith

theorem mkr_sym_weaken {ι : Type*} {k l : ℕ} {S : ι → Pos → ℝ} (hS : MkrSym k S) (h : l ≤ k) :
    MkrSym l S := by
  refine ⟨hS.1, fun m => ?_⟩
  obtain ⟨C, hC, hb⟩ := hS.2 m
  exact ⟨C, hC, fun i y => (hb i y).trans
    (mul_le_mul_of_nonneg_left (mkr_jbi_anti y (by omega)) hC)⟩

theorem mkr_sym_S1 (h : MkrCut φ) : MkrSym (ι := {a : ℝ // 1 ≤ a}) 2 (fun a => mkr_S1 φ a.1) := by
  have h3 := mkr_sym_reindex (mkr_sym_jb 3) (fun _ : {a : ℝ // 1 ≤ a} => ())
  have h2 := mkr_sym_reindex (mkr_sym_jb 2) (fun _ : {a : ℝ // 1 ≤ a} => ())
  exact mkr_sym_add (mkr_sym_weaken h3 (by omega))
    (by simpa using mkr_sym_mul (mkr_sym_phi h) h2)

theorem mkr_sym_U (h : MkrCut φ) :
    MkrSym (ι := {a : ℝ // 1 ≤ a} × {a : ℝ // 1 ≤ a}) 2 (fun p => mkr_U φ p.1.1 p.2.1) := by
  have h1 := mkr_sym_reindex (mkr_sym_phi h) (Prod.fst : {a : ℝ // 1 ≤ a} × {a : ℝ // 1 ≤ a} → _)
  have h2 := mkr_sym_reindex (mkr_sym_phi h) (Prod.snd : {a : ℝ // 1 ≤ a} × {a : ℝ // 1 ≤ a} → _)
  have hj := mkr_sym_reindex (mkr_sym_jb 2) (fun _ : {a : ℝ // 1 ≤ a} × {a : ℝ // 1 ≤ a} => ())
  have hm := mkr_sym_add (mkr_sym_one (ι := {a : ℝ // 1 ≤ a} × {a : ℝ // 1 ≤ a})) (mkr_sym_neg h1)
  have := mkr_sym_mul (mkr_sym_mul hm h2) hj
  have he : (fun p : {a : ℝ // 1 ≤ a} × {a : ℝ // 1 ≤ a} => mkr_U φ p.1.1 p.2.1) =
      fun i y => (1 + -mkr_phi φ i.1.1 y) * mkr_phi φ i.2.1 y * (mkr_jb y)⁻¹ ^ 2 := by
    funext p y
    unfold mkr_U
    ring
  rw [he]
  exact this

theorem mkr_U_range (h : MkrCut φ) (a b : ℝ) (y : Pos) : 0 ≤ mkr_U φ a b y ∧ mkr_U φ a b y ≤ (mkr_jb y)⁻¹ ^ 2 := by
  have h1 := h.range ‖a⁻¹ • y‖
  have h2 := h.range ‖b⁻¹ • y‖
  have hj := pow_nonneg (mkr_jbi_pos y).le 2
  unfold mkr_U mkr_phi
  have h3 : 0 ≤ (1 - φ ‖a⁻¹ • y‖) * φ ‖b⁻¹ • y‖ := mul_nonneg (by linarith) h2.1
  have h4 : (1 - φ ‖a⁻¹ • y‖) * φ ‖b⁻¹ • y‖ ≤ 1 :=
    (mul_le_of_le_one_left h2.1 (by linarith)).trans h2.2
  exact ⟨mul_nonneg h3 hj, mul_le_of_le_one_left hj h4⟩

theorem mkr_U_zero_ev (h : MkrCut φ) (a b : ℝ) (hb : 0 < b) (y : Pos) (hy : 2 * b < ‖y‖) :
    mkr_U φ a b =ᶠ[nhds y] fun _ => (0 : ℝ) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
  have : mkr_phi φ b z = 0 := by
    unfold mkr_phi
    apply h.outer
    show 2 ≤ ‖b⁻¹ • z‖
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hb.le, le_inv_mul_iff₀ hb]
    linarith
  unfold mkr_U
  rw [this, mul_zero, zero_mul]

theorem mkr_jbi_far (y : Pos) (b : ℝ) (hb : 1 ≤ b) (hy : ‖y‖ ≤ 2 * b) :
    (mkr_jb y)⁻¹ ^ 2 ≤ 3 * b * (mkr_jb y)⁻¹ ^ 3 := by
  have hj : mkr_jb y ≤ 3 * b := by linarith [mkr_jb_le y]
  have h0 := mkr_jb_pos y
  rw [pow_succ _ 2]
  have h1 : 1 ≤ 3 * b * (mkr_jb y)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div h0]
    exact hj
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (mkr_jbi_pos y).le 2)
  rw [mul_one] at h2
  exact h2.trans_eq (by ring)

/-- Jets of the row integrand along affine arguments. -/
theorem mkr_G_jets (h : MkrCut φ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b β : ℝ), 1 ≤ a → 1 ≤ b → β ≤ 1 → b * β ≤ 1 →
    ∀ (y₀ w₀ : Pos) (A B : Pos →L[ℝ] Pos), ‖A‖ ≤ 10 → ‖B‖ ≤ β → ∀ m, 1 ≤ m → m ≤ n → ∀ x : Pos,
      ‖iteratedFDeriv ℝ m (fun x => mkr_G φ a b (y₀ + A x) (w₀ + B x)) x‖ ≤ C * (mkr_jb (y₀ + A x))⁻¹ ^ 3 := by
  have h1 := mkr_sym_S1 φ h
  have hU := mkr_sym_U φ h
  have hc := mkr_sym_phi h
  choose C₁ hC₁ b₁ using h1.2
  choose C₂ hC₂ b₂ using hU.2
  choose C₃ hC₃ b₃ using hc.2
  let M₁ := ∑ k ∈ Finset.range (n + 1), C₁ k
  let M₂ := ∑ k ∈ Finset.range (n + 1), C₂ k
  let M₃ := ∑ k ∈ Finset.range (n + 1), C₃ k
  have hM₁ : ∀ k ≤ n, C₁ k ≤ M₁ := fun k hk =>
    Finset.single_le_sum (fun j _ => hC₁ j) (Finset.mem_range.mpr (by omega))
  have hM₂ : ∀ k ≤ n, C₂ k ≤ M₂ := fun k hk =>
    Finset.single_le_sum (fun j _ => hC₂ j) (Finset.mem_range.mpr (by omega))
  have hM₃ : ∀ k ≤ n, C₃ k ≤ M₃ := fun k hk =>
    Finset.single_le_sum (fun j _ => hC₃ j) (Finset.mem_range.mpr (by omega))
  have hM₁0 : 0 ≤ M₁ := Finset.sum_nonneg fun j _ => hC₁ j
  have hM₂0 : 0 ≤ M₂ := Finset.sum_nonneg fun j _ => hC₂ j
  have hM₃0 : 0 ≤ M₃ := Finset.sum_nonneg fun j _ => hC₃ j
  refine ⟨M₁ * 10 ^ n + 2 ^ n * (M₂ * 10 ^ n * M₃ * 3), by positivity, ?_⟩
  intro a b β ha hb hβ hbβ y₀ w₀ A B hA hB m hm hmn x
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hB
  have le_inf : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ∞ := fun k => by exact_mod_cast le_top
  set S := mkr_S1 φ a with hS
  set U := mkr_U φ a b with hUd
  set c := mkr_phi φ 1 with hcd
  have hSs : ContDiff ℝ ∞ S := h1.1 ⟨a, ha⟩
  have hUs : ContDiff ℝ ∞ U := hU.1 (⟨a, ha⟩, ⟨b, hb⟩)
  have hcs : ContDiff ℝ ∞ c := hc.1 ⟨1, le_rfl⟩
  have hy : ContDiff ℝ ∞ (fun x => A x + y₀) := A.contDiff.add contDiff_const
  have hw : ContDiff ℝ ∞ (fun x => B x + w₀) := B.contDiff.add contDiff_const
  set Sx := fun x => S (A x + y₀) with hSx
  set Ux := fun x => U (A x + y₀) with hUx
  set cx := fun x => c (B x + w₀) with hcx
  have hSxs : ContDiff ℝ ∞ Sx := hSs.comp hy
  have hUxs : ContDiff ℝ ∞ Ux := hUs.comp hy
  have hcxs : ContDiff ℝ ∞ cx := hcs.comp hw
  have he : (fun x => mkr_G φ a b (y₀ + A x) (w₀ + B x)) = fun x => Sx x + Ux x * cx x := by
    funext x
    rw [add_comm y₀, add_comm w₀]
    rfl
  rw [he, add_comm y₀]
  set J := (mkr_jb (A x + y₀))⁻¹ with hJ
  have hJ0 : 0 ≤ J := (mkr_jbi_pos _).le
  have hadd : iteratedFDeriv ℝ m (fun x => Sx x + Ux x * cx x) x =
      iteratedFDeriv ℝ m Sx x + iteratedFDeriv ℝ m (fun x => Ux x * cx x) x :=
    iteratedFDeriv_add_apply (hSxs.of_le (le_inf m)).contDiffAt ((hUxs.mul hcxs).of_le (le_inf m)).contDiffAt
  rw [hadd]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have h2 := norm_iteratedFDeriv_affine_le S A y₀ m (hSs.of_le (le_inf m)) x
    refine h2.trans ?_
    have h3 : ‖iteratedFDeriv ℝ m S (A x + y₀)‖ ≤ M₁ * J ^ 3 :=
      (b₁ m ⟨a, ha⟩ _).trans (mul_le_mul (hM₁ m hmn) (mkr_jbi_anti _ (by omega))
        (pow_nonneg hJ0 _) hM₁0)
    refine (mul_le_mul h3 (pow_le_pow_left₀ (norm_nonneg _) hA m) (by positivity)
      (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hmn)
      (by positivity)).trans_eq (by ring)
  · refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hUxs hcxs x (n := m) (le_inf m)).trans ?_
    have hterm : ∀ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ‖iteratedFDeriv ℝ k Ux x‖ *
        ‖iteratedFDeriv ℝ (m - k) cx x‖ ≤ (m.choose k : ℝ) * (M₂ * 10 ^ n * M₃ * 3 * J ^ 3) := by
      intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hUk : ‖iteratedFDeriv ℝ k Ux x‖ ≤ M₂ * J ^ (2 + k) * 10 ^ n := by
        refine (norm_iteratedFDeriv_affine_le U A y₀ k (hUs.of_le (le_inf k)) x).trans ?_
        refine mul_le_mul ((b₂ k (⟨a, ha⟩, ⟨b, hb⟩) _).trans
          (mul_le_mul_of_nonneg_right (hM₂ k (by omega)) (pow_nonneg hJ0 _)))
          ((pow_le_pow_left₀ (norm_nonneg _) hA k).trans
            (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by omega))) (by positivity) (by positivity)
      have hck : ‖iteratedFDeriv ℝ (m - k) cx x‖ ≤ M₃ * β ^ (m - k) := by
        refine (norm_iteratedFDeriv_affine_le c B w₀ (m - k) (hcs.of_le (le_inf _)) x).trans ?_
        refine mul_le_mul ((b₃ (m - k) ⟨1, le_rfl⟩ _).trans ((mul_le_mul (hM₃ _ (by omega))
          (pow_le_one₀ (mkr_jbi_pos _).le (mkr_jbi_le _)) (pow_nonneg (mkr_jbi_pos _).le _) hM₃0).trans_eq
          (mul_one _))) (pow_le_pow_left₀ (norm_nonneg _) hB _) (by positivity) hM₃0
      by_cases hfar : 2 * b < ‖A x + y₀‖
      · have hz : iteratedFDeriv ℝ k Ux x = 0 := by
          have hev : Ux =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            have := mkr_U_zero_ev φ h a b (by linarith) _ hfar
            exact this.comp_tendsto hy.continuous.continuousAt
          rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · ext; simp
          · rw [iteratedFDeriv_const_of_ne hk0.ne']; rfl
        rw [hz, norm_zero, zero_mul]
        positivity
      have hnear := not_lt.mp hfar
      refine (mul_le_mul hUk hck (norm_nonneg _) (by positivity)).trans ?_
      have hkey : J ^ (2 + k) * β ^ (m - k) ≤ 3 * J ^ 3 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · have h4 : β ^ (m - 0) ≤ β := by
            rw [Nat.sub_zero]
            exact pow_le_of_le_one hβ0 hβ (by omega)
          have h5 := mkr_jbi_far (A x + y₀) b hb hnear
          rw [← hJ] at h5
          rw [add_zero]
          refine (mul_le_mul h5 h4 (pow_nonneg hβ0 _) (by positivity)).trans ?_
          have h6 := mul_le_mul_of_nonneg_left hbβ (show 0 ≤ 3 * J ^ 3 by positivity)
          rw [mul_one] at h6
          exact le_trans (le_of_eq (by ring)) h6
        · have h4 : J ^ (2 + k) ≤ J ^ 3 := mkr_jbi_anti _ (by omega)
          have h5 : β ^ (m - k) ≤ 1 := pow_le_one₀ hβ0 hβ
          refine (mul_le_mul h4 h5 (pow_nonneg hβ0 _) (pow_nonneg hJ0 _)).trans ?_
          have := pow_nonneg hJ0 3
          linarith
      have := mul_le_mul_of_nonneg_left hkey (show 0 ≤ M₂ * 10 ^ n * M₃ by positivity)
      exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) = 2 ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [hsum]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hmn)
      (by positivity)).trans_eq (by ring)

theorem mkr_G_contDiff (h : MkrCut φ) (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ContDiff ℝ ∞ (fun p : Pos × Pos => mkr_G φ a b p.1 p.2) := by
  have h1 := (mkr_sym_S1 φ h).1 ⟨a, ha⟩
  have h2 := (mkr_sym_U φ h).1 (⟨a, ha⟩, ⟨b, hb⟩)
  have h3 := (mkr_sym_phi h).1 ⟨1, le_rfl⟩
  exact (h1.comp contDiff_fst).add ((h2.comp contDiff_fst).mul (h3.comp contDiff_snd))

theorem mkr_G_contDiff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : MkrCut φ)
    (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (f g : E → Pos) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => mkr_G φ a b (f x) (g x)) :=
  (mkr_G_contDiff φ h a b ha hb).comp₂ hf hg

/-- Value differences of the row integrand are paid by the first row integrand. -/
theorem mkr_G_diff (h : MkrCut φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ), 1 ≤ a → 1 ≤ b →
    ∀ (y y' w w' : Pos), ‖y' - y‖ ≤ 1 →
      |mkr_G φ a b y' w' - mkr_G φ a b y w| ≤ C * (mkr_jb y)⁻¹ ^ 3 * (‖y' - y‖ + b * ‖w' - w‖) := by
  obtain ⟨C₁, hC₁, b₁⟩ := (mkr_sym_S1 φ h).2 1
  obtain ⟨C₂, hC₂, b₂⟩ := (mkr_sym_U φ h).2 1
  obtain ⟨C₃, hC₃, b₃⟩ := (mkr_sym_phi h).2 1
  refine ⟨8 * (C₁ + C₂) + 24 * C₃, by positivity, ?_⟩
  intro a b ha hb y y' w w' hd
  have le_one : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  set J := (mkr_jb y)⁻¹ with hJ
  have hJ0 : 0 ≤ J := (mkr_jbi_pos _).le
  have hnear : ∀ z : Pos, ‖z - y‖ ≤ 1 → (mkr_jb z)⁻¹ ^ 3 ≤ 8 * J ^ 3 := by
    intro z hz
    have h1 : mkr_jb y ≤ 2 * mkr_jb z := by
      have h2 : mkr_jb y ≤ mkr_jb z + 1 := by
        have h3 := mkr_jb_sq y
        have h4 := mkr_jb_sq z
        have h5 : ‖y‖ ≤ ‖z‖ + 1 := by
          have := norm_le_norm_add_norm_sub z y
          linarith
        have h6 := mkr_norm_le_jb z
        nlinarith [mkr_jb_pos y, mkr_jb_pos z, norm_nonneg y, norm_nonneg z]
      linarith [mkr_jb_ge z]
    have h7 : (mkr_jb z)⁻¹ ≤ 2 * J := by
      rw [hJ, ← div_eq_mul_inv, le_div_iff₀ (mkr_jb_pos y), inv_mul_le_iff₀ (mkr_jb_pos z)]
      linarith
    exact (pow_le_pow_left₀ (mkr_jbi_pos _).le h7 3).trans_eq (by ring)
  -- the derivative at fixed velocity
  set c := mkr_phi φ 1 w with hc
  have hc0 : 0 ≤ c ∧ c ≤ 1 := h.range _
  set f := fun z => mkr_G φ a b z w with hf
  have hSs := (mkr_sym_S1 φ h).1 ⟨a, ha⟩
  have hUs := (mkr_sym_U φ h).1 (⟨a, ha⟩, ⟨b, hb⟩)
  have hfd : ∀ z, DifferentiableAt ℝ f z := fun z =>
    ((hSs.differentiable (by simp)).differentiableAt).add
      (((hUs.differentiable (by simp)).differentiableAt).mul_const c)
  have hfb : ∀ z ∈ closedBall y 1, ‖fderiv ℝ f z‖ ≤ 8 * (C₁ + C₂) * J ^ 3 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : fderiv ℝ f z = fderiv ℝ (mkr_S1 φ a) z + c • fderiv ℝ (mkr_U φ a b) z := by
      refine (((hSs.differentiable (by simp)) z).hasFDerivAt.add ?_).fderiv
      exact ((hUs.differentiable (by simp)) z).hasFDerivAt.mul_const c
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hc0.1]
    have h2 : ‖fderiv ℝ (mkr_S1 φ a) z‖ ≤ C₁ * (mkr_jb z)⁻¹ ^ 3 := by
      rw [← norm_iteratedFDeriv_one]
      exact b₁ ⟨a, ha⟩ z
    have h3 : ‖fderiv ℝ (mkr_U φ a b) z‖ ≤ C₂ * (mkr_jb z)⁻¹ ^ 3 := by
      rw [← norm_iteratedFDeriv_one]
      exact b₂ (⟨a, ha⟩, ⟨b, hb⟩) z
    have h4 := hnear z hz
    refine (add_le_add h2 ((mul_le_of_le_one_left (norm_nonneg _) hc0.2).trans h3)).trans ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_left h4 (add_nonneg hC₁ hC₂)).trans_eq (by ring)
  have hpart1 : |f y' - f y| ≤ 8 * (C₁ + C₂) * J ^ 3 * ‖y' - y‖ := by
    rw [← Real.norm_eq_abs]
    exact (convex_closedBall y 1).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hfd z) hfb
      (mem_closedBall_self zero_le_one) (by rwa [mem_closedBall, dist_eq_norm])
  have hpart2 : |mkr_G φ a b y' w' - f y'| ≤ 24 * C₃ * J ^ 3 * (b * ‖w' - w‖) := by
    have he : mkr_G φ a b y' w' - f y' = mkr_U φ a b y' * (mkr_phi φ 1 w' - mkr_phi φ 1 w) := by
      rw [hf]
      unfold mkr_G
      ring
    have hcs := (mkr_sym_phi h).1 ⟨1, le_rfl⟩
    have hlip : |mkr_phi φ 1 w' - mkr_phi φ 1 w| ≤ C₃ * ‖w' - w‖ := by
      rw [← Real.norm_eq_abs]
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
        (fun z _ => (hcs.differentiable (by simp)) z) (fun z _ => ?_) convex_univ trivial trivial
      rw [← norm_iteratedFDeriv_one]
      exact (b₃ ⟨1, le_rfl⟩ z).trans (mul_le_of_le_one_right hC₃
        (pow_le_one₀ (mkr_jbi_pos _).le (mkr_jbi_le _)))
    rw [he, abs_mul, abs_of_nonneg (mkr_U_range φ h a b y').1]
    by_cases hfar : 2 * b < ‖y'‖
    · rw [(mkr_U_zero_ev φ h a b (by linarith) _ hfar).eq_of_nhds, zero_mul]
      positivity
    have h5 := (mkr_U_range φ h a b y').2.trans (mkr_jbi_far y' b hb (not_lt.mp hfar))
    have h6 := hnear y' hd
    have h7 : mkr_U φ a b y' ≤ 24 * b * J ^ 3 := by
      refine h5.trans ?_
      exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by ring)
    refine (mul_le_mul h7 hlip (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have he : mkr_G φ a b y w = f y := rfl
  rw [he]
  have htri := abs_sub_le (mkr_G φ a b y' w') (f y') (f y)
  refine htri.trans ((add_le_add hpart2 hpart1).trans ?_)
  have hbw : 0 ≤ b * ‖w' - w‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have h8 : 0 ≤ J ^ 3 * ‖y' - y‖ := mul_nonneg (pow_nonneg hJ0 _) (norm_nonneg _)
  have h9 : 0 ≤ J ^ 3 * (b * ‖w' - w‖) := mul_nonneg (pow_nonneg hJ0 _) hbw
  nlinarith [mul_nonneg hC₃ h8, mul_nonneg (add_nonneg hC₁ hC₂) h9]

end ChaosF.S7
