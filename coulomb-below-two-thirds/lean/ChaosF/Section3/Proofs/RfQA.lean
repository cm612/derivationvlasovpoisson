module

public import ChaosF.Section3.Proofs.CpPreB
public import ChaosF.Section3.Proofs.CpPreF
public import ChaosF.Section3.Proofs.CpPC
public import ChaosF.Section3.Proofs.CpBalB
public import ChaosF.Section3.Proofs.RfDefs
public import ChaosF.Section3.MixedDefs
public import ChaosF.Section3.Proofs.RfQC

/-! # Part F, Section 3: the signed estimate on all labels of one prefix (FILE RfQA, prefix `rf_`)

The common set-up of `capacity_of` (CpCap) and `rf_q_piece` (RfQ): `cp_pre` is applied with the entry
times `0` (so that the current set is all of `A`), the gain term, the exterior term and the tail are
bounded, and the pair and jump terms are written with the rows `rf_L` and the densities
`f_i = (U/s²) Q_i + Σ_active a⁻¹`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

/-- The abstract final combination of `rf_q_pre`. -/
lemma rf_q_alg {C0 C₀ Λ n Jr Z R I T1 T2 T3 T4 Tl : ℝ}
    (hC0 : 0 ≤ C0) (hC₀ : 0 ≤ C₀) (hΛ : 1 ≤ Λ) (hn : 0 ≤ n) (hJ : 1 ≤ Jr) (hZ : 0 ≤ Z) (hR : 0 ≤ R)
    (h : I ≤ C0 * Λ ^ 2 * (T1 + T2 + T3 + T4) + Tl)
    (h1 : T1 ≤ n * Z) (h2 : T2 ≤ C₀ * Jr ^ 3 * Z) (h3 : T3 ≤ 4 * Jr ^ 3 * Z)
    (h4 : T4 ≤ Jr ^ 2 * R + 2 * Jr ^ 3 * Z) (hl : Tl ≤ C0 * (4 * Λ) * Z) :
    I ≤ C0 * (C₀ + 10) * Λ ^ 2 * (Z * (n + Jr ^ 3) + Jr ^ 2 * R) := by
  have hJ3 : 1 ≤ Jr ^ 3 := one_le_pow₀ hJ
  have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
  have hS : T1 + T2 + T3 + T4 ≤ n * Z + (C₀ + 6) * (Jr ^ 3 * Z) + Jr ^ 2 * R := by
    nlinarith
  have hl' : Tl ≤ C0 * Λ ^ 2 * (4 * (Jr ^ 3 * Z)) := by
    refine hl.trans ?_
    have h5 : Z ≤ Jr ^ 3 * Z := le_mul_of_one_le_left hZ hJ3
    have h6 : Λ * Z ≤ Λ ^ 2 * (Jr ^ 3 * Z) :=
      mul_le_mul hΛ2 h5 hZ (by positivity)
    have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hC0 (by norm_num : (0:ℝ) ≤ 4))
    nlinarith
  have hc : 0 ≤ C0 * Λ ^ 2 := mul_nonneg hC0 (sq_nonneg _)
  have hkey : n * Z + (C₀ + 10) * (Jr ^ 3 * Z) + Jr ^ 2 * R ≤
      (C₀ + 10) * (Z * (n + Jr ^ 3) + Jr ^ 2 * R) := by
    have h7 : 0 ≤ (C₀ + 9) * (n * Z) := mul_nonneg (by linarith) (mul_nonneg hn hZ)
    have h8 : 0 ≤ (C₀ + 9) * (Jr ^ 2 * R) := mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hR)
    nlinarith
  calc I ≤ C0 * Λ ^ 2 * (T1 + T2 + T3 + T4) + Tl := h
    _ ≤ C0 * Λ ^ 2 * (n * Z + (C₀ + 6) * (Jr ^ 3 * Z) + Jr ^ 2 * R) +
          C0 * Λ ^ 2 * (4 * (Jr ^ 3 * Z)) := add_le_add (mul_le_mul_of_nonneg_left hS hc) hl'
    _ = C0 * Λ ^ 2 * (n * Z + (C₀ + 10) * (Jr ^ 3 * Z) + Jr ^ 2 * R) := by ring
    _ ≤ C0 * Λ ^ 2 * ((C₀ + 10) * (Z * (n + Jr ^ 3) + Jr ^ 2 * R)) :=
        mul_le_mul_of_nonneg_left hkey hc
    _ = _ := by ring

/-- **The signed estimate on all the labels of `A`** (speed `U`, box width `w ≤ W = P.U`, `J = W/w`):
`∫ Σ Q_i ≤ C L² (k s²/U (#slabs + J³) + J² (s²/U) R)`. -/
theorem rf_q_pre (hS : Work.SignedUnif) (Cz C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ (P : Work.Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ),
      Work.Data ζ P (1 / 100000) C₀ 3 A entry γ t → t ≤ 1 → (N : ℝ) ^ (-(3 : ℝ)) ≤ P.ε →
      ∀ (U w Vb : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
        (X V Xd Vd : ℕ → cp_Lat → ℝ → Pos) (J : Finset ℝ),
      w ≤ P.U → cp_Slabs P.ε U w M σ σ' a → (∀ m ∈ M, 0 ≤ σ m ∧ σ' m ≤ t) →
      (∀ x ∈ J, x ∈ Icc 0 t) → (∀ m ∈ M, σ m ∈ J ∧ σ' m ∈ J) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ t → Disjoint (Ioo a' b') (J : Set ℝ) →
        ContDiffOn ℝ 1 (X m e) (Icc a' b') ∧ ContDiffOn ℝ 1 (V m e) (Icc a' b')) →
      (∀ m ∈ M, ∀ e ∈ 𝒞 m, Continuous (X m e) ∧ Continuous (V m e)) →
      (∀ u ∈ Ioo 0 t, u ∉ J → ∀ m ∈ M, ∀ e ∈ 𝒞 m, HasDerivAt (X m e) (Xd m e u) u ∧
        HasDerivAt (V m e) (Vd m e u) u ∧ ‖Vd m e u‖ ≤ Vb ∧
        16 * (100 * logScale N) * ‖Xd m e u - V m e u‖ ≤ U / 8) →
      (∀ u ∈ Icc 0 t, ∀ m ∈ M, ∀ e ∈ 𝒞 m, U / 4 ≤ ‖w • (mx_pt e).2 - V m e u‖ ∧
        ‖X m e u‖ ≤ (N : ℝ) ^ (2 * 3)) →
      (∀ u ∈ Icc 0 t, ∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖w • (mx_pt e).2 - V m e u‖ ≤ 8 * U) →
      0 ≤ Vb → 8 * (Vb * t) ≤ U → (logScale N) ^ 2 * w ≤ U / 16 → U ≤ (N : ℝ) ^ 5 →
      ∫ u in (0 : ℝ)..t, ∑ i ∈ A, cp_Qp P.ε (Work.s P N) w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 ≤
        C * logScale N ^ 2 * (P.k * (Work.s P N) ^ 2 / U * (M.card + (P.U / w) ^ 3)
          + (P.U / w) ^ 2 * ((Work.s P N) ^ 2 / U * rf_R P A γ t w U M σ σ' a 𝒞 X)) := by
  have hΔ : sigmaStar < 1 / 100000 := by norm_num [sigmaStar, eta]
  have hδ : sigmaStar / 2 < (1 / 500000 : ℝ) := by norm_num [sigmaStar, eta]
  obtain ⟨C0, hC0, N₁, hpre⟩ := cp_pre hS cp_balStmt Cz (1 / 100000) C₀ (1 / 500000) hΔ hC₀ hδ 3
  obtain ⟨N₂, hL64⟩ := rf_logbig 64
  refine ⟨C0 * (C₀ + 10) * 10000, by positivity, max N₁ N₂, ?_⟩
  intro ζ hζ hCz N hN hN2 P A entry γ t hD ht1 hεlo U w Vb M σ σ' a 𝒞 X V Xd Vd J hwP hSl hσ hJ hσJ
    hC1 hCont hder hbox1 hbox2 hVb hVbt hLw hU5
  have hε : 0 < P.ε := hD.pos.2.1
  have hW : 0 < P.U := hD.pos.1
  have hk1 : 1 ≤ P.k := hD.pos.2.2.1
  have hk0 : 0 ≤ P.k := by linarith
  have ht0 : 0 ≤ t := hD.horizon.1
  obtain ⟨-, hw, hwU, hU⟩ := hSl.pos
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 := rf_one_le_log hN2
  have hL := hL64 N (by omega)
  set L := logScale N with hLdef
  have hcharge : 0 < charge N := by
    change 0 < (N : ℝ)⁻¹
    exact inv_pos.2 hx
  set s := Work.s P N with hsdef
  have hs2 : s ^ 2 = charge N / P.ε := Real.sq_sqrt (div_pos hcharge hε).le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hspos : 0 < s ^ 2 := by rw [hs2]; exact div_pos hcharge hε
  have hmem : ∀ u : ℝ, 0 ≤ u → Sparse.members A (fun _ => (0 : ℝ)) u = A := fun u hu => by
    unfold Sparse.members
    exact Finset.filter_true_of_mem fun _ _ => hu
  -- the data with the entry times `0`
  have hext : ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A (fun _ => (0 : ℝ)) u,
        ‖Work.acc ζ P.ε (Sparse.members A (fun _ => (0 : ℝ)) u) (γ u) i‖ =
      ∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖ := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht0] at hu
    simp only [hmem u hu.1]
  have hD0 : Work.Data ζ P (1 / 100000) C₀ 3 A (fun _ => (0 : ℝ)) γ t :=
    { pos := hD.pos, poly := hD.poly, card := hD.card, small := hD.small, horizon := hD.horizon,
      system := hD.system, box := hD.box, exterior := hD.exterior,
      exteriorB := hext ▸ hD.exterior, outside := hD.outside, outside_small := hD.outside_small }
  have hγc : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (γ u i).2) (Icc 0 t) := fun i => cp_IS_cont hD.system i
  have hγb : ∀ u ∈ Icc 0 t, ∀ i ∈ A, ‖(γ u i).1‖ ≤ (N : ℝ) ^ (2 * 3) := fun u hu i _ => by
    refine (norm_fst_le _).trans ((hD.box i u hu).trans ?_)
    have e : (N : ℝ) ^ ((3 : ℕ) : ℝ) = (N : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ _
    rw [e]
    exact pow_le_pow_right₀ hx1 (by norm_num)
  set Λ : ℝ := 100 * L with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; linarith
  have hεinv : 1 / P.ε ≤ (N : ℝ) ^ 3 := by
    have e : (N : ℝ) ^ (-(3 : ℝ)) = ((N : ℝ) ^ (3 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx.le, ← Real.rpow_natCast]; norm_num
    rw [e] at hεlo
    rw [div_le_iff₀ hε]
    have := mul_le_mul_of_nonneg_left hεlo (pow_nonneg hx.le 3)
    rwa [mul_inv_cancel₀ (pow_pos hx 3).ne'] at this
  have hlog : 1 + Real.log (2 + 4 * (N : ℝ) ^ (2 * 3) / P.ε) ≤ Λ := by
    have h1 : 4 * (N : ℝ) ^ (2 * 3) / P.ε ≤ 4 * (N : ℝ) ^ 9 := by
      have e : 4 * (N : ℝ) ^ (2 * 3) / P.ε = 4 * (N : ℝ) ^ 6 * (1 / P.ε) := by ring
      have e2 : 4 * (N : ℝ) ^ 9 = 4 * (N : ℝ) ^ 6 * (N : ℝ) ^ 3 := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left hεinv (by positivity)
    have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have h3 : (8 : ℝ) ≤ (N : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hN2r 3
      norm_num at this; linarith
    have h9 : (1 : ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hx1
    have h2 : 2 + 4 * (N : ℝ) ^ (2 * 3) / P.ε ≤ (N : ℝ) ^ 12 := by
      have e : (N : ℝ) ^ 12 = (N : ℝ) ^ 3 * (N : ℝ) ^ 9 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right h3 (le_trans zero_le_one h9)
      linarith
    have hpos : 0 < 2 + 4 * (N : ℝ) ^ (2 * 3) / P.ε := by positivity
    have h4 := Real.log_le_log hpos h2
    rw [Real.log_pow] at h4
    have h5 : Real.log (N : ℝ) ≤ L := by
      rw [hLdef]
      exact Real.log_le_log hx (by linarith : (N : ℝ) ≤ 2 * N)
    push_cast at h4
    rw [hΛdef]; linarith
  have key := hpre ζ hζ hCz N (by omega) hN2 P A (fun _ => (0 : ℝ)) γ t hD0 U w Vb Λ L M σ σ' a 𝒞 X V Xd Vd J
    hwP hSl hσ hJ hσJ hC1 hCont hder hbox1 hbox2 hγb hVb hΛ1 hlog hLw
  rw [← hsdef] at key
  rw [hext] at key
  have hLHS : ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A (fun _ => (0 : ℝ)) u,
        cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 =
      ∫ u in (0 : ℝ)..t, ∑ i ∈ A, cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht0] at hu
    simp only [hmem u hu.1]
  rw [hLHS] at key
  set B0 : ℝ := Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε with hB0def
  have hB00 : 0 ≤ B0 := add_nonneg (div_nonneg hVb (sq_nonneg _)) (div_nonneg (Real.exp_pos _).le hε.le)
  have hIq : ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members A (fun _ => (0 : ℝ)) u,
        ∑ l ∈ (Sparse.members A (fun _ => (0 : ℝ)) u).erase i,
          Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) *
            (cp_Qp P.ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2
              + s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U
                + Vb / U ^ 2 + Real.exp (-L ^ 2 / 8) / P.ε)) =
      ∫ u in (0 : ℝ)..t, ∑ i ∈ A, (s ^ 2 / U * (rf_L P.ε A γ i u * rf_dens P.ε s w U M σ σ' a 𝒞 X γ i u)
        + s ^ 2 * B0 * rf_L P.ε A γ i u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht0] at hu
    simp only [hmem u hu.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    have e : ∑ l ∈ A.erase i, Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) = rf_L P.ε A γ i u := rfl
    rw [e, hB0def]
    unfold rf_dens
    have hsne : s ≠ 0 := fun h => by rw [h] at hspos; simp at hspos
    have hUne : U ≠ 0 := hU.ne'
    field_simp
    ring
  have hJs : ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ Sparse.members A (fun _ => (0 : ℝ)) τ,
        ∑ l ∈ (Sparse.members A (fun _ => (0 : ℝ)) τ).erase i,
          Sparse.mu (‖(γ τ i).1 - (γ τ l).1‖ / P.ε) * (s ^ 2 / U) =
      ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ A, s ^ 2 / U * rf_L P.ε A γ i τ := by
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτ0 : 0 ≤ τ := by
      rcases Finset.mem_union.1 hτ with h | h
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
        exact (hJ _ (hσJ m hm).1).1
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
        exact (hJ _ (hσJ m hm).2).1
    rw [hmem τ hτ0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, mul_comm]
    rfl
  rw [hIq, hJs] at key
  -- integrability
  have hLc : ∀ i, ContinuousOn (fun u => rf_L P.ε A γ i u) (Icc 0 t) := fun i =>
    rf_L_contOn hε A γ (fun j => (hγc j).1) i
  have hLI : ∀ i, IntervalIntegrable (fun u => rf_L P.ε A γ i u) volume 0 t := fun i =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht0]; exact hLc i)
  have hfI : ∀ i, IntervalIntegrable
      (fun u => rf_L P.ε A γ i u * rf_dens P.ε s w U M σ σ' a 𝒞 X γ i u) volume 0 t := fun i =>
    (cp_PC_mul (cp_PC_of_continuousOn (hLc i))
      (rf_dens_PC hε (fun m hm e he => (hCont m hm e he).1) hγc i)).intervalIntegrable_of le_rfl ht0 le_rfl
  -- the parameters of the bounds
  set W := P.U with hWdef
  set j : ℝ := W / w with hjdef
  have hj1 : 1 ≤ j := by rw [hjdef, le_div_iff₀ hw]; linarith
  set k := P.k with hkdef
  set Z : ℝ := k * s ^ 2 / U with hZdef
  have hZ0 : 0 ≤ Z := div_nonneg (mul_nonneg hk0 (sq_nonneg _)) hU.le
  set lam : ℝ := s ^ 2 / W ^ 2 with hlamdef
  have hlam0 : 0 ≤ lam := div_nonneg (sq_nonneg _) (sq_nonneg _)
  set R := rf_R P A γ t w U M σ σ' a 𝒞 X with hRdef
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    refine Finset.sum_nonneg fun i _ => add_nonneg (intervalIntegral.integral_nonneg ht0 fun u _ => ?_)
      (Finset.sum_nonneg fun τ _ => mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
        (rf_L_nonneg hε A γ i τ))
    exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (rf_L_nonneg hε A γ i u))
      (rf_dens_nonneg hε hU.le (fun m hm => (hSl.slab m hm).2.2) i u)
  have hAk : (A.card : ℝ) ≤ k := hD.card
  -- the smallness of `λ k`
  set y : ℝ := (N : ℝ) ^ (-(1 / 200000 : ℝ)) with hydef
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx.le _
  have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hy2 : y ^ 2 = (N : ℝ) ^ (-(1 / 100000 : ℝ)) := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hsm : k * (s ^ 2 / W ^ 2) ≤ y ^ 2 := by
    rw [hy2, hs2]; exact hD.small
  have hlamk : lam * k ≤ 1 := by
    rw [hlamdef, mul_comm]
    exact hsm.trans (pow_le_one₀ hy0 hy1)
  -- the terms
  have h1 : (M.card : ℝ) * A.card * s ^ 2 / U ≤ M.card * Z := by
    have e : (M.card : ℝ) * Z = M.card * k * s ^ 2 / U := by rw [hZdef]; ring
    rw [e]
    gcongr
  have h2 : s ^ 2 / (U * w) * (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖) ≤ C₀ * j ^ 3 * Z := by
    refine (mul_le_mul_of_nonneg_left hD.exterior (div_nonneg (sq_nonneg _) (mul_pos hU hw).le)).trans ?_
    have e : s ^ 2 / (U * w) * (C₀ * P.k * P.U) = C₀ * j * Z := by
      rw [hjdef, hZdef, ← hkdef, ← hWdef]; field_simp
    rw [e]
    have : j ≤ j ^ 3 := le_self_pow₀ hj1 (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC₀.le) hZ0
  have h3 : (N : ℝ) ^ (1 / 500000 : ℝ) * (s ^ 2 / (U * w ^ 2)) * (1 + W / w) * Work.gain P N ≤
      4 * j ^ 3 * Z := by
    have hg : Work.gain P N ≤ 2 * k * W ^ 2 * y := by
      unfold Work.gain
      rw [← hsdef]
      exact rf_gain_alg hk1 hW hs0 hy0 hy1 hsm
    have hNy : (N : ℝ) ^ (1 / 500000 : ℝ) * y ≤ 1 := by
      rw [hydef, ← Real.rpow_add hx]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have hgain0 : 0 ≤ Work.gain P N := by
      unfold Work.gain
      rw [← hsdef, ← hWdef, ← hkdef]
      have := Real.rpow_nonneg hk0 (3 / 2 : ℝ)
      positivity
    have hq0 : 0 ≤ s ^ 2 / (U * w ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
    have h1j : 1 + W / w ≤ 2 * j := by rw [← hjdef]; linarith
    have h1j0 : 0 ≤ 1 + W / w := by rw [← hjdef]; linarith
    have hNd0 : 0 ≤ (N : ℝ) ^ (1 / 500000 : ℝ) := Real.rpow_nonneg hx.le _
    have hg2 : (N : ℝ) ^ (1 / 500000 : ℝ) * Work.gain P N ≤ 2 * k * W ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hg hNd0).trans ?_
      have e : (N : ℝ) ^ (1 / 500000 : ℝ) * (2 * k * W ^ 2 * y) =
          2 * k * W ^ 2 * ((N : ℝ) ^ (1 / 500000 : ℝ) * y) := by ring
      rw [e]
      exact mul_le_of_le_one_right (by positivity) hNy
    calc (N : ℝ) ^ (1 / 500000 : ℝ) * (s ^ 2 / (U * w ^ 2)) * (1 + W / w) * Work.gain P N
        = s ^ 2 / (U * w ^ 2) * (1 + W / w) * ((N : ℝ) ^ (1 / 500000 : ℝ) * Work.gain P N) := by ring
      _ ≤ s ^ 2 / (U * w ^ 2) * (2 * j) * (2 * k * W ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1j hq0) hg2 (mul_nonneg hNd0 hgain0)
            (mul_nonneg hq0 (by linarith))
      _ = 4 * j ^ 3 * Z := by rw [hjdef, hZdef]; field_simp; ring
  -- the tail
  have hexp : Real.exp (-L ^ 2 / 8) ≤ ((N : ℝ) ^ 8)⁻¹ := by
    have h5 : Real.log (N : ℝ) ≤ L := by
      rw [hLdef]
      exact Real.log_le_log hx (by linarith : (N : ℝ) ≤ 2 * N)
    have e : ((N : ℝ) ^ 8)⁻¹ = Real.exp (-(8 * Real.log N)) := by
      rw [Real.exp_neg]
      have h8 : (8 : ℝ) * Real.log N = Real.log ((N : ℝ) ^ 8) := by rw [Real.log_pow]; norm_num
      rw [h8, Real.exp_log (pow_pos hx 8)]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have h64 : 64 * L ≤ L ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith
  have htail : t * (Real.exp (-L ^ 2 / 8) / P.ε) ≤ 1 / U := by
    have h6 : Real.exp (-L ^ 2 / 8) / P.ε ≤ ((N : ℝ) ^ 5)⁻¹ := by
      have e : Real.exp (-L ^ 2 / 8) / P.ε = Real.exp (-L ^ 2 / 8) * (1 / P.ε) := by ring
      have e2 : ((N : ℝ) ^ 5)⁻¹ = ((N : ℝ) ^ 8)⁻¹ * (N : ℝ) ^ 3 := by field_simp
      rw [e, e2]
      exact mul_le_mul hexp hεinv (div_nonneg zero_le_one hε.le) (by positivity)
    have h7 : ((N : ℝ) ^ 5)⁻¹ ≤ 1 / U := by
      rw [one_div]
      exact inv_anti₀ hU hU5
    exact (mul_le_of_le_one_left (div_nonneg (Real.exp_pos _).le hε.le) ht1).trans (h6.trans h7)
  have hVt : t * (Vb / U ^ 2) ≤ 1 / U := by
    have e : t * (Vb / U ^ 2) = (Vb * t) / U * (1 / U) := by field_simp
    rw [e]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one hU]
    have := mul_nonneg hVb ht0
    linarith
  have hB0t : t * B0 ≤ 2 / U := by
    rw [hB0def, mul_add]
    refine (add_le_add hVt htail).trans (le_of_eq ?_)
    ring
  have h4 : s ^ 2 / w ^ 2 * (∫ u in (0 : ℝ)..t, ∑ i ∈ A,
        (s ^ 2 / U * (rf_L P.ε A γ i u * rf_dens P.ε s w U M σ σ' a 𝒞 X γ i u)
          + s ^ 2 * B0 * rf_L P.ε A γ i u))
      + s ^ 2 / w ^ 2 * ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ A, s ^ 2 / U * rf_L P.ε A γ i τ ≤
      j ^ 2 * (s ^ 2 / U * R) + 2 * j ^ 3 * Z := by
    have hsw : s ^ 2 / w ^ 2 = j ^ 2 * lam := by rw [hjdef, hlamdef]; field_simp
    have hint : ∫ u in (0 : ℝ)..t, ∑ i ∈ A,
          (s ^ 2 / U * (rf_L P.ε A γ i u * rf_dens P.ε s w U M σ σ' a 𝒞 X γ i u)
            + s ^ 2 * B0 * rf_L P.ε A γ i u) =
        ∑ i ∈ A, (s ^ 2 / U * (∫ u in (0 : ℝ)..t, rf_L P.ε A γ i u * rf_dens P.ε s w U M σ σ' a 𝒞 X γ i u)
          + s ^ 2 * B0 * (∫ u in (0 : ℝ)..t, rf_L P.ε A γ i u)) := by
      rw [intervalIntegral.integral_finsetSum fun i _ => ((hfI i).const_mul _).add ((hLI i).const_mul _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_add ((hfI i).const_mul _) ((hLI i).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hRe : R = ∑ i ∈ A, (lam * (∫ u in (0 : ℝ)..t, rf_L P.ε A γ i u * rf_dens P.ε s w U M σ σ' a 𝒞 X γ i u)
        + lam * ∑ τ ∈ M.image σ ∪ M.image σ', rf_L P.ε A γ i τ) := by
      rw [hRdef]
      unfold rf_R
      rw [← hsdef, ← hWdef, ← hlamdef]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← intervalIntegral.integral_const_mul, Finset.mul_sum]
      congr 1
      exact intervalIntegral.integral_congr fun u _ => by ring
    have hrest : ∑ i ∈ A, lam * (∫ u in (0 : ℝ)..t, rf_L P.ε A γ i u) ≤ k * t := by
      have hi : ∀ i ∈ A, lam * (∫ u in (0 : ℝ)..t, rf_L P.ε A γ i u) ≤ t := by
        intro i _
        have h8 : ∫ u in (0 : ℝ)..t, rf_L P.ε A γ i u ≤ ∫ _u in (0 : ℝ)..t, k :=
          intervalIntegral.integral_mono_on ht0 (hLI i) intervalIntegrable_const
            (fun u _ => (rf_L_le_card hε A γ i u).trans hAk)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h8
        refine (mul_le_mul_of_nonneg_left h8 hlam0).trans ?_
        have e : lam * (t * k) = t * (lam * k) := by ring
        rw [e]
        exact mul_le_of_le_one_right ht0 hlamk
      refine (Finset.sum_le_card_nsmul A _ t hi).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hAk ht0
    have hsplit : s ^ 2 / w ^ 2 * (∫ u in (0 : ℝ)..t, ∑ i ∈ A,
          (s ^ 2 / U * (rf_L P.ε A γ i u * rf_dens P.ε s w U M σ σ' a 𝒞 X γ i u)
            + s ^ 2 * B0 * rf_L P.ε A γ i u))
        + s ^ 2 / w ^ 2 * ∑ τ ∈ M.image σ ∪ M.image σ', ∑ i ∈ A, s ^ 2 / U * rf_L P.ε A γ i τ =
        j ^ 2 * (s ^ 2 / U * R) + j ^ 2 * (s ^ 2 * B0) * ∑ i ∈ A, lam * (∫ u in (0 : ℝ)..t, rf_L P.ε A γ i u) := by
      rw [hint, hsw, hRe, Finset.sum_comm (s := M.image σ ∪ M.image σ')]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_add, Finset.mul_sum]
      have e : ∑ τ ∈ M.image σ ∪ M.image σ', j ^ 2 * lam * (s ^ 2 / U * rf_L P.ε A γ i τ) =
          ∑ τ ∈ M.image σ ∪ M.image σ', j ^ 2 * (s ^ 2 / U * (lam * rf_L P.ε A γ i τ)) :=
        Finset.sum_congr rfl fun τ _ => by ring
      rw [e]
      ring
    rw [hsplit]
    refine add_le_add le_rfl ?_
    have h9 : j ^ 2 * (s ^ 2 * B0) * (∑ i ∈ A, lam * (∫ u in (0 : ℝ)..t, rf_L P.ε A γ i u)) ≤
        j ^ 2 * (s ^ 2 * B0) * (k * t) :=
      mul_le_mul_of_nonneg_left hrest (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hB00))
    refine h9.trans ?_
    have e : j ^ 2 * (s ^ 2 * B0) * (k * t) = j ^ 2 * (k * s ^ 2) * (t * B0) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left hB0t (mul_nonneg (sq_nonneg _) (mul_nonneg hk0 (sq_nonneg _)))).trans ?_
    have e2 : j ^ 2 * (k * s ^ 2) * (2 / U) = 2 * j ^ 2 * Z := by rw [hZdef]; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj1 (by norm_num)) (by norm_num)) hZ0
  have hl : C0 * A.card * t * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) *
      Real.exp (-L ^ 2 / 4)) ≤ C0 * (4 * Λ) * Z := by
    have he48 : Real.exp (-L ^ 2 / 4) ≤ Real.exp (-L ^ 2 / 8) := by
      refine Real.exp_le_exp.2 ?_
      have := sq_nonneg L
      linarith
    have he1 : Real.exp (-L ^ 2 / 4) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := sq_nonneg L
      linarith
    have hinner : Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) * Real.exp (-L ^ 2 / 4) ≤
        2 * Λ * B0 := by
      have hv : 0 ≤ Vb * Λ / U ^ 2 := div_nonneg (mul_nonneg hVb (by linarith)) (sq_nonneg _)
      have h10 : 1 / P.ε + Λ / P.ε ≤ 2 * Λ / P.ε := by
        rw [← add_div]; gcongr; linarith
      have h11 : (1 / P.ε + Λ / P.ε) * Real.exp (-L ^ 2 / 4) ≤ 2 * Λ / P.ε * Real.exp (-L ^ 2 / 8) :=
        mul_le_mul h10 he48 (Real.exp_pos _).le (div_nonneg (by linarith) hε.le)
      have h12 : Vb * Λ / U ^ 2 * Real.exp (-L ^ 2 / 4) ≤ Vb * Λ / U ^ 2 := mul_le_of_le_one_right hv he1
      have e : 2 * Λ * B0 = Vb * Λ / U ^ 2 + Vb * Λ / U ^ 2 + 2 * Λ / P.ε * Real.exp (-L ^ 2 / 8) := by
        rw [hB0def]; ring
      rw [e, add_mul]
      linarith
    have h13 : C0 * A.card * t * s ^ 2 * (Vb * Λ / U ^ 2 + (1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2) *
        Real.exp (-L ^ 2 / 4)) ≤ C0 * k * t * s ^ 2 * (2 * Λ * B0) := by
      refine mul_le_mul (by gcongr) hinner ?_ (by positivity)
      have hv : 0 ≤ Vb * Λ / U ^ 2 := div_nonneg (mul_nonneg hVb (by linarith)) (sq_nonneg _)
      have h14 : 0 ≤ 1 / P.ε + Λ / P.ε + Vb * Λ / U ^ 2 :=
        add_nonneg (add_nonneg (div_nonneg zero_le_one hε.le) (div_nonneg (by linarith) hε.le)) hv
      exact add_nonneg hv (mul_nonneg h14 (Real.exp_pos _).le)
    refine h13.trans ?_
    have e : C0 * k * t * s ^ 2 * (2 * Λ * B0) = C0 * (2 * Λ) * (k * s ^ 2) * (t * B0) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left hB0t (mul_nonneg (mul_nonneg hC0.le (by linarith))
      (mul_nonneg hk0 (sq_nonneg _)))).trans (le_of_eq ?_)
    rw [hZdef]; ring
  have final := rf_q_alg (C0 := C0) (C₀ := C₀) (Λ := Λ) (n := (M.card : ℝ)) (Jr := j) (Z := Z)
    (R := s ^ 2 / U * R) (T1 := (M.card : ℝ) * A.card * s ^ 2 / U)
    hC0.le hC₀.le hΛ1 (Nat.cast_nonneg _) hj1 hZ0 (mul_nonneg (div_nonneg (sq_nonneg _) hU.le) hR0)
    (by
      refine key.trans (le_of_eq ?_)
      rw [add_assoc (_ + _ + _)]) h1 h2 h3 h4 hl
  refine final.trans (le_of_eq ?_)
  rw [hΛdef]; ring

end ChaosF.Proofs
