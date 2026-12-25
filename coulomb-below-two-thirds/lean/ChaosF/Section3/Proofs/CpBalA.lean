module

public import ChaosF.Section3.Proofs.CpDefs
public import ChaosF.Section3.Proofs.CpTransB2
public import ChaosF.Section3.Proofs.CpDiffSum
public import ChaosF.Section3.Proofs.CpTest
public import ChaosF.Section3.Proofs.EncCountB
public import ChaosF.Section3.WorkDefs
public import ChaosF.Section3.SparseDefs

/-! # Part F, Section 3: the balance inequality at one time (FILE CpBalA, prefix `cp_`, theorem
`cp_bal_point`)

At a fixed time `u`, for a finite set `S` of particles, the transport derivative `cp_Dtot` of the
test function along the true trajectories is bounded below by `(1/520) Q` minus error terms. The
internal forces of `S` on its own particles are antisymmetric, so they are symmetrised over the
pairs `i < l`; the difference of the velocity derivative at `x_i` and `x_l` is controlled by
`cp_t6`, the external force by `cp_g_deriv`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The Coulomb acceleration of particle `i` by all other particles of the configuration. -/
noncomputable def cp_acc (ζ : ℝ → ℝ) (ε : ℝ) {N : ℕ} (Z : Config N) (i : Fin N) : Pos :=
  charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ ε ((Z i).1 - (Z l).1)

/-- The transport derivative of the test function at particle `i`, including the acceleration
term `∂_v g · cp_acc`. -/
noncomputable def cp_Dtot (ζ : ℝ → ℝ) (ε U s w : ℝ) {N : ℕ} (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos) (u : ℝ)
    (Z : Config N) (i : Fin N) : ℝ :=
  cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u (Z i).1 (Z i).2 +
    fderiv ℝ (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u (Z i).1 v) (Z i).2 (cp_acc ζ ε Z i)

/-- The velocity derivative of `cp_g` at position `x` and velocity `v`, as a linear map. -/
noncomputable def cp_Aop (ε U s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v : Pos) : Pos →L[ℝ] ℝ :=
  fderiv ℝ (fun v' => cp_g ε U s w M σ σ' a 𝒞 X V u x v') v

lemma cp_coreForce_neg (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) :
    coreForce ζ ε (-x) = -coreForce ζ ε x := by
  unfold coreForce
  by_cases hx : x = 0
  · simp [hx]
  · have hx' : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [if_neg hx, if_neg hx', norm_neg, smul_neg, smul_neg]

lemma cp_acc_split (ζ : ℝ → ℝ) (ε : ℝ) {N : ℕ} (S : Finset (Fin N)) (Z : Config N) (i : Fin N) :
    cp_acc ζ ε Z i = ∑ l ∈ S.erase i, charge N • coreForce ζ ε ((Z i).1 - (Z l).1)
      + Work.acc ζ ε S Z i := by
  classical
  have h1 : (Finset.univ.erase i).filter (fun l => l ∈ S) = S.erase i := by
    ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  have h2 : (Finset.univ.erase i).filter (fun l => l ∉ S) =
      Finset.univ.filter (fun l => l ∉ S ∧ l ≠ i) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  unfold cp_acc Work.acc
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun l => l ∈ S), h1, h2,
    smul_add, Finset.smul_sum]

lemma cp_Qp_nonneg_bal (ε s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v : Pos) (hε : 0 < ε) :
    0 ≤ cp_Qp ε s w M σ σ' a 𝒞 X u x v := by
  unfold cp_Qp
  refine mul_nonneg (sq_nonneg s) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun e _ => ?_)
  exact div_nonneg (by unfold cp_be; exact (mx_be_pos _).le) (add_nonneg hε.le (norm_nonneg _))

lemma cp_AA_nonneg {ε U w : ℝ} {M : Finset ℕ} {σ σ' a : ℕ → ℝ} (hS : cp_Slabs ε U w M σ σ' a)
    (u : ℝ) : 0 ≤ ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹ :=
  Finset.sum_nonneg fun m hm => (inv_nonneg.2 (hS.slab m (Finset.mem_filter.1 hm).1).2.2.le)

lemma cp_logs {ε R Λ : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (h : 1 + Real.log (2 + 4 * R / ε) ≤ Λ) :
    1 + Real.log (1 + 2 * R / ε) ≤ Λ ∧ 1 + Real.log (2 + 2 * (2 * R) / ε) ≤ Λ ∧
      Real.log (2 + 2 * R / ε) ≤ Λ := by
  have hA : 0 ≤ 2 * R / ε := div_nonneg (by linarith) hε.le
  have hB : 2 * R / ε ≤ 4 * R / ε := div_le_div_of_nonneg_right (by linarith) hε.le
  have hC : 2 * (2 * R) / ε = 4 * R / ε := by ring
  have h1 : Real.log (1 + 2 * R / ε) ≤ Real.log (2 + 4 * R / ε) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (2 + 2 * (2 * R) / ε) ≤ Real.log (2 + 4 * R / ε) := by
    rw [hC]
  have h3 : Real.log (2 + 2 * R / ε) ≤ Real.log (2 + 4 * R / ε) :=
    Real.log_le_log (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

lemma cp_err_bound {C4 Vb Λ U ε : ℝ} (L : ℝ) (hC4 : 0 ≤ C4) (hε : 0 < ε) (_hU : 0 < U)
    (hVb : 0 ≤ Vb) (hΛ : 1 ≤ Λ) :
    C4 * (Vb * Λ / U ^ 2) + (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2) * C4 * Real.exp (-L ^ 2 / 4)
      ≤ 6 * C4 * (Vb * Λ / U ^ 2 + (1 / ε + Λ / ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4)) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hp : 0 ≤ Vb * Λ / U ^ 2 := div_nonneg (mul_nonneg hVb hΛ0) (sq_nonneg U)
  have hq : 0 ≤ 1 / ε := one_div_nonneg.2 hε.le
  have hr : 0 ≤ Λ / ε := div_nonneg hΛ0 hε.le
  have he : 0 ≤ Real.exp (-L ^ 2 / 4) := (Real.exp_pos _).le
  have h1 : 1 / (520 * ε) ≤ 1 / ε := one_div_le_one_div_of_le hε (by linarith)
  have h2 : 6 * Λ / ε = 6 * (Λ / ε) := by ring
  have h3 : 3 * Vb * Λ / U ^ 2 = 3 * (Vb * Λ / U ^ 2) := by ring
  have hB : 1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2
      ≤ 6 * (1 / ε + Λ / ε + Vb * Λ / U ^ 2) := by
    rw [h2, h3]; linarith
  nlinarith [mul_le_mul_of_nonneg_right hB (mul_nonneg hC4 he), mul_nonneg hC4 hp,
    mul_nonneg (mul_nonneg hC4 hq) he]

/-- **Balance at one time.** -/
theorem cp_bal_point : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (ζ : ℝ → ℝ) (S : Finset (Fin N))
    (Z : Config N) (ε U w s Vb Λ L R : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos) (Xd Vd : ℕ → cp_Lat → Pos) (u : ℝ),
    cp_Slabs ε U w M σ σ' a → 0 ≤ Vb → 1 ≤ Λ → 1 + Real.log (2 + 4 * R / ε) ≤ Λ →
    L ^ 2 * w ≤ U / 16 →
    (∀ m ∈ M, u ≠ σ m ∧ u ≠ σ' m) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e) u) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (V m e) (Vd m e) u) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖Vd m e‖ ≤ Vb) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, 16 * Λ * ‖Xd m e - V m e u‖ ≤ U / 8) →
    (∀ m ∈ M, ∀ e ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e).2 - V m e u‖) →
    (∀ i ∈ S, ‖(Z i).1‖ ≤ R) → (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖X m e u‖ ≤ R) →
    (1 / 520) * ∑ i ∈ S, cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 ≤
      ∑ i ∈ S, cp_Dtot ζ ε U s w M σ σ' a 𝒞 X V Xd Vd u Z i
        + C * (S.card : ℝ) * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / ε + Λ / ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4))
        + C * Λ * s ^ 2 / (U * w) * ∑ i ∈ S, ‖Work.acc ζ ε S Z i‖
        - ∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l),
            (fderiv ℝ (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u (Z l).1 v) (Z i).2
              - fderiv ℝ (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u (Z l).1 v) (Z l).2)
              (charge N • coreForce ζ ε ((Z i).1 - (Z l).1))
        + C * Λ * ∑ i ∈ S, ∑ l ∈ S.erase i, ‖(Z i).1 - (Z l).1‖ * Sparse.pairF ζ ε Z i l
            * (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w)
              + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) := by
  obtain ⟨C4, hC40, hC4⟩ := cp_t4'
  obtain ⟨C6, hC60, hC6⟩ := cp_t6
  obtain ⟨Cd, hCd⟩ := cp_g_deriv
  obtain ⟨C, hCeq⟩ : ∃ C : ℝ, 6 * C4 + max Cd 0 + C6 = C := ⟨_, rfl⟩
  refine ⟨C, ?_, ?_⟩
  · linarith [le_max_right Cd 0]
  intro N ζ S Z ε U w s Vb Λ L R M σ σ' a 𝒞 X V Xd Vd u hS hVb hΛ1 hΛ hL hne hX hV hVd hdev
    hvel hxR hXR
  obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
  have hΛ0 : 0 ≤ Λ := by linarith
  have hcharge : 0 ≤ charge N := by unfold charge; positivity
  have hCd' : Cd ≤ C := by linarith [le_max_left Cd 0, le_max_right Cd 0]
  have hC6' : C6 ≤ C := by linarith [le_max_right Cd 0]
  have hC6C : 6 * C4 ≤ C := by linarith [le_max_right Cd 0]
  have hC0 : 0 ≤ C := by linarith [le_max_right Cd 0]
  have hRi : ∀ i ∈ S, 0 ≤ R := fun i hi => (norm_nonneg _).trans (hxR i hi)
  have hEE0 : 0 ≤ Vb * Λ / U ^ 2 + (1 / ε + Λ / ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4) := by
    have hp : 0 ≤ Vb * Λ / U ^ 2 := div_nonneg (mul_nonneg hVb hΛ0) (sq_nonneg U)
    have hq : 0 ≤ 1 / ε + Λ / ε + Vb * Λ / U ^ 2 :=
      add_nonneg (add_nonneg (one_div_nonneg.2 hε.le) (div_nonneg hΛ0 hε.le)) hp
    exact add_nonneg hp (mul_nonneg hq (Real.exp_pos _).le)
  -- the transport bound at each particle
  have hD : ∀ i ∈ S, (1 / 520) * cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 ≤
      cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u (Z i).1 (Z i).2 +
        C * (s ^ 2 * (Vb * Λ / U ^ 2 + (1 / ε + Λ / ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4))) := by
    intro i hi
    obtain ⟨h1, -, -⟩ := cp_logs hε (hRi i hi) hΛ
    have hx : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖(Z i).1 - X m e u‖ ≤ 2 * R := fun m hm e he =>
      (norm_sub_le _ _).trans (by linarith [hxR i hi, hXR m hm e he])
    have h4 := (hC4 ε U w s Vb Λ (2 * R) L M σ σ' a 𝒞 X V Xd Vd u (Z i).1 (Z i).2 hS hVb hΛ1
      h1 hL hne hX hV hx hVd hdev hvel).2
    have h5 := cp_err_bound (C4 := C4) (Vb := Vb) (Λ := Λ) (U := U) (ε := ε) L hC40 hε hU hVb hΛ1
    have hE0 : 0 ≤ Vb * Λ / U ^ 2 + (1 / ε + Λ / ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4) := hEE0
    have h6 := mul_le_mul_of_nonneg_right hC6C hE0
    have h7 : s ^ 2 * (C4 * (Vb * Λ / U ^ 2) + (1 / (520 * ε) + 6 * Λ / ε + 3 * Vb * Λ / U ^ 2)
        * C4 * Real.exp (-L ^ 2 / 4)) ≤ s ^ 2 * (C * (Vb * Λ / U ^ 2 + (1 / ε + Λ / ε + Vb * Λ / U ^ 2)
        * Real.exp (-L ^ 2 / 4))) :=
      mul_le_mul_of_nonneg_left (le_trans h5 h6) (sq_nonneg s)
    have h8 : s ^ 2 * (C * (Vb * Λ / U ^ 2 + (1 / ε + Λ / ε + Vb * Λ / U ^ 2)
        * Real.exp (-L ^ 2 / 4))) = C * (s ^ 2 * (Vb * Λ / U ^ 2 + (1 / ε + Λ / ε + Vb * Λ / U ^ 2)
        * Real.exp (-L ^ 2 / 4))) := by ring
    linarith [h4, h7, h8]
  -- the work term
  have hW : ∀ i ∈ S, -(cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (Work.acc ζ ε S Z i))
      ≤ C * Λ * s ^ 2 / (U * w) * ‖Work.acc ζ ε S Z i‖ := by
    intro i hi
    obtain ⟨-, -, h3⟩ := cp_logs hε (hRi i hi) hΛ
    have hd := hCd ε U w s M σ σ' a 𝒞 X V hS u R (Z i).1 (Z i).2 1 (by norm_num) (hxR i hi) hXR
    rw [norm_iteratedFDeriv_one, pow_one] at hd
    have hlog0 : 0 ≤ Real.log (2 + 2 * R / ε) := Real.log_nonneg (by
      linarith [div_nonneg (by linarith [hRi i hi] : (0:ℝ) ≤ 2 * R) hε.le])
    have hop := ContinuousLinearMap.le_opNorm (cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2)
      (Work.acc ζ ε S Z i)
    have hP : 0 ≤ s ^ 2 * (U⁻¹ * w⁻¹) :=
      mul_nonneg (sq_nonneg s) (mul_nonneg (inv_nonneg.2 hU.le) (inv_nonneg.2 hw.le))
    have hcl : Cd * Real.log (2 + 2 * R / ε) ≤ C * Λ := mul_le_mul hCd' h3 hlog0 hC0
    have hF : ‖cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2‖ ≤ C * Λ * (s ^ 2 * (U⁻¹ * w⁻¹)) := by
      unfold cp_Aop
      calc _ ≤ Cd * s ^ 2 * Real.log (2 + 2 * R / ε) * (U⁻¹ * w⁻¹) := hd
        _ = (Cd * Real.log (2 + 2 * R / ε)) * (s ^ 2 * (U⁻¹ * w⁻¹)) := by ring
        _ ≤ (C * Λ) * (s ^ 2 * (U⁻¹ * w⁻¹)) := mul_le_mul_of_nonneg_right hcl hP
    have hfin := mul_le_mul_of_nonneg_right hF (norm_nonneg (Work.acc ζ ε S Z i))
    have hneg := neg_le_abs (cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (Work.acc ζ ε S Z i))
    rw [← Real.norm_eq_abs] at hneg
    have heq : C * Λ * s ^ 2 / (U * w) * ‖Work.acc ζ ε S Z i‖
        = C * Λ * (s ^ 2 * (U⁻¹ * w⁻¹)) * ‖Work.acc ζ ε S Z i‖ := by ring
    linarith [hop, hfin, hneg, heq]
  have hpnn : ∀ i l : Fin N, 0 ≤ Sparse.pairF ζ ε Z i l := fun i l => by
    unfold Sparse.pairF; exact mul_nonneg hcharge (norm_nonneg _)
  have hBnn : ∀ i : Fin N, 0 ≤ (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) := fun i => add_nonneg
    (div_nonneg (cp_Qp_nonneg_bal ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 hε) (mul_nonneg hU.le hw.le))
    (div_nonneg (mul_nonneg (sq_nonneg s) (cp_AA_nonneg hS u)) (mul_nonneg hU.le (sq_nonneg w)))
  -- the pairwise bound on the velocity derivative difference, from cp_t6
  have hfirst : ∀ i ∈ S, ∀ l ∈ S, -(cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) - cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1))) ≤ C * Λ * (‖(Z i).1 - (Z l).1‖ * Sparse.pairF ζ ε Z i l * (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) := by
    intro i hi l hl
    obtain ⟨-, h2, -⟩ := cp_logs hε (hRi i hi) hΛ
    have hxi : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖(Z i).1 - X m e u‖ ≤ 2 * R := fun m hm e he =>
      (norm_sub_le _ _).trans (by linarith [hxR i hi, hXR m hm e he])
    have hxl : ∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖(Z l).1 - X m e u‖ ≤ 2 * R := fun m hm e he =>
      (norm_sub_le _ _).trans (by linarith [hxR l hl, hXR m hm e he])
    have h6 := hC6 ε U s w M σ σ' a 𝒞 X V u (2 * R) Λ (Z i).1 (Z l).1 (Z i).2 hS hΛ1 h2 hxi hxl
    have hBeq : s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹ / (U * w ^ 2))
        = s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2) := by
      rw [mul_div_assoc, Finset.sum_div]
    rw [hBeq] at h6
    have hKn : ‖(charge N • coreForce ζ ε ((Z i).1 - (Z l).1))‖ = Sparse.pairF ζ ε Z i l := by
      rw [Sparse.pairF, norm_smul, Real.norm_of_nonneg hcharge]
    have hdiff : cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) - cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) = (iteratedFDeriv ℝ 1 (cp_g ε U s w M σ σ' a 𝒞 X V u (Z i).1) (Z i).2
        - iteratedFDeriv ℝ 1 (cp_g ε U s w M σ σ' a 𝒞 X V u (Z l).1) (Z i).2) (fun _ => (charge N • coreForce ζ ε ((Z i).1 - (Z l).1))) := by
      simp only [cp_Aop, sub_apply, iteratedFDeriv_one_apply]
    have hb := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 1
        (cp_g ε U s w M σ σ' a 𝒞 X V u (Z i).1) (Z i).2
        - iteratedFDeriv ℝ 1 (cp_g ε U s w M σ σ' a 𝒞 X V u (Z l).1) (Z i).2) (fun _ => (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)))
    simp only [Fin.prod_univ_one] at hb
    have hfn : ‖cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) - cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1))‖ ≤ C6 * Λ * ‖(Z i).1 - (Z l).1‖ * (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) * ‖(charge N • coreForce ζ ε ((Z i).1 - (Z l).1))‖ := by
      rw [hdiff]
      exact hb.trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
    rw [hKn] at hfn
    have hX0 : 0 ≤ Λ * ‖(Z i).1 - (Z l).1‖ * Sparse.pairF ζ ε Z i l * (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hΛ0 (norm_nonneg _)) (hpnn i l)) (hBnn i)
    have hcomp := mul_le_mul_of_nonneg_right hC6' hX0
    have habs := neg_le_abs (cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) - cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)))
    rw [← Real.norm_eq_abs] at habs
    linarith [hfn, hcomp, habs]
  -- the decomposition of the derivative of `cp_Dtot`
  have hsplit : ∀ i ∈ S, cp_Dtot ζ ε U s w M σ σ' a 𝒞 X V Xd Vd u Z i =
      cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u (Z i).1 (Z i).2 +
        (∑ l ∈ S.erase i, cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) + cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (Work.acc ζ ε S Z i)) := by
    intro i _
    unfold cp_Dtot
    rw [cp_acc_split ζ ε S Z i]
    simp only [cp_Aop, map_add, map_sum]
  have hsumG : ∑ i ∈ S, cp_Dtot ζ ε U s w M σ σ' a 𝒞 X V Xd Vd u Z i =
      ∑ i ∈ S, cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u (Z i).1 (Z i).2 +
        (∑ i ∈ S, ∑ l ∈ S.erase i, cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) + ∑ i ∈ S, cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (Work.acc ζ ε S Z i)) := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- antisymmetry of the internal forces
  have hsym := ec_pair_sym S
    (fun i kk => cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 kk)
    (fun i l => charge N • coreForce ζ ε ((Z i).1 - (Z l).1))
    (fun l kk => map_neg _ _)
    (fun i l => by
      show charge N • coreForce ζ ε ((Z l).1 - (Z i).1)
        = -(charge N • coreForce ζ ε ((Z i).1 - (Z l).1))
      rw [show (Z l).1 - (Z i).1 = -((Z i).1 - (Z l).1) from (neg_sub _ _).symm,
        cp_coreForce_neg, smul_neg])
  beta_reduce at hsym
  have hcomb : ∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l), (cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) - cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z l).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)))
      = ∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l), (cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) - cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)))
        + ∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l), (cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) - cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z l).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    ring
  have hsigned : ∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l),
      ((fderiv ℝ (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u (Z l).1 v) (Z i).2
        - fderiv ℝ (fun v => cp_g ε U s w M σ σ' a 𝒞 X V u (Z l).1 v) (Z l).2) (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)))
      = ∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l), (cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) - cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z l).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1))) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro l _
    unfold cp_Aop
    rfl
  have hA1 : -(∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l), (cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1)) - cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z l).1 (Z i).2 (charge N • coreForce ζ ε ((Z i).1 - (Z l).1))))
      ≤ ∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l), C * Λ * (‖(Z i).1 - (Z l).1‖ * Sparse.pairF ζ ε Z i l * (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro i hi
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro l hl
    exact hfirst i hi l (Finset.mem_filter.1 hl).1
  have hsub : ∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l), C * Λ * (‖(Z i).1 - (Z l).1‖ * Sparse.pairF ζ ε Z i l * (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)))
      ≤ ∑ i ∈ S, ∑ l ∈ S.erase i, C * Λ * (‖(Z i).1 - (Z l).1‖ * Sparse.pairF ζ ε Z i l * (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) := by
    apply Finset.sum_le_sum; intro i hi
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl
      obtain ⟨hlS, hil⟩ := Finset.mem_filter.1 hl
      exact Finset.mem_erase.2 ⟨hil.ne', hlS⟩
    · intro l _ _
      exact mul_nonneg (mul_nonneg hC0 hΛ0) (mul_nonneg (mul_nonneg (norm_nonneg _) (hpnn i l)) (hBnn i))
  have hFeq : ∑ i ∈ S, ∑ l ∈ S.erase i, C * Λ * (‖(Z i).1 - (Z l).1‖ * Sparse.pairF ζ ε Z i l * (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2)))
      = C * Λ * ∑ i ∈ S, ∑ l ∈ S.erase i, (‖(Z i).1 - (Z l).1‖ * Sparse.pairF ζ ε Z i l * (cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 / (U * w) + s ^ 2 * (∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / (U * w ^ 2))) := by
    simp only [Finset.mul_sum]
  have hWsum : -(∑ i ∈ S, cp_Aop ε U s w M σ σ' a 𝒞 X V u (Z i).1 (Z i).2 (Work.acc ζ ε S Z i)) ≤ C * Λ * s ^ 2 / (U * w) * ∑ i ∈ S, ‖Work.acc ζ ε S Z i‖ := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hW i hi
  have hsum1 : (1 / 520) * ∑ i ∈ S, cp_Qp ε s w M σ σ' a 𝒞 X u (Z i).1 (Z i).2 ≤
      ∑ i ∈ S, cp_Dg ε U s w M σ σ' a 𝒞 X V Xd Vd u (Z i).1 (Z i).2 +
        (S.card : ℝ) * (C * (s ^ 2 * (Vb * Λ / U ^ 2 + (1 / ε + Λ / ε + Vb * Λ / U ^ 2)
          * Real.exp (-L ^ 2 / 4)))) := by
    rw [Finset.mul_sum]
    have := Finset.sum_le_sum hD
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
    exact this
  linarith [hsum1, hsumG, hsym, hcomb, hsigned, hA1, hsub, hFeq, hWsum]

end ChaosF.Proofs
