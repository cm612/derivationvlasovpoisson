module
public import RepulsiveChaos.Long.Discard.CellBudgets
public import RepulsiveChaos.Long.Discard.FastCount
public import RepulsiveChaos.Long.Discard.Accel
public import RepulsiveChaos.Fast.Count.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

noncomputable def discardCount {n : ℕ} (P : Fin n → Fin n → ℝ × ℝ → Prop) : ℝ≥0∞ :=
    ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e, if P i j e then 1 else 0

theorem discardCount_full {n : ℕ} (P : Fin n → Fin n → ℝ × ℝ → Prop) :
    discardCount P = ∑ i, ∑ j, ∑' e, if i < j ∧ P i j e then (1:ℝ≥0∞) else 0 := by
  unfold discardCount
  apply Finset.sum_congr rfl
  intro i _
  rw [show Finset.Ioi i = Finset.univ.filter (fun j => i < j) from by ext j; simp,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h]

theorem discardCount_split {n : ℕ} (P A B C D : Fin n → Fin n → ℝ × ℝ → Prop)
    (h : ∀ i j e, i < j → P i j e → A i j e ∨ B i j e ∨ C i j e ∨ D i j e) :
    discardCount P ≤ discardCount A + discardCount B + discardCount C + discardCount D := by
  unfold discardCount
  simp only [← Finset.sum_add_distrib,← ENNReal.tsum_add]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j hj
  apply ENNReal.tsum_le_tsum
  intro e
  by_cases hp : P i j e
  · have hh := h i j e (Finset.mem_Ioi.mp hj) hp
    by_cases hA : A i j e <;> by_cases hB : B i j e <;>
      by_cases hC : C i j e <;> by_cases hD : D i j e <;>
      simp [hp,hA,hB,hC,hD] at * <;> norm_num
  · simp [hp]

/-- Uniform scalar constants may be pulled outside arbitrary weighted cell sums. -/
theorem discard_cell_factor {n : ℕ} (H s J0 eta K : ℝ) (hK : 0 ≤ K)
    (Q : Fin n → ℤ → ℤ → Prop) :
    (∑ i, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Q i x.1 x.2 then
      ENNReal.ofReal (K*eta/(heightUnit x.1)^2) else 0) =
    ENNReal.ofReal K * ∑ i, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Q i x.1 x.2 then
      ENNReal.ofReal (eta/(heightUnit x.1)^2) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  by_cases hx : prefixCell H s J0 x ∧ Q i x.1 x.2
  · rw [if_pos hx,if_pos hx,← ENNReal.ofReal_mul hK]
    congr 1
    ring
  · simp [hx]

/-- Restricting to the lower admissible height lets each boundary/exterior cell be charged
by the same maximum weight. -/
theorem discard_cells_small {n : ℕ} (H s J0 eta k l : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hη : 0 < eta)
    (Q : Fin n → ℤ → ℤ → Prop) :
    (∑ i, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧
        ((1/2)*Real.sqrt (eta/(k*l)) ≤ heightUnit x.1 ∧ Q i x.1 x.2) then
        ENNReal.ofReal (eta/(heightUnit x.1)^2) else 0) ≤
      ENNReal.ofReal (4*k*l) * ∑ i, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Q i x.1 x.2 then (1:ℝ≥0∞) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : prefixCell H s J0 x ∧ ((1/2)*Real.sqrt (eta/(k*l)) ≤ heightUnit x.1 ∧ Q i x.1 x.2)
  · rw [if_pos hx,if_pos ⟨hx.1,hx.2.2⟩,mul_one]
    exact ENNReal.ofReal_le_ofReal (small_cell_weight_scalar eta l k (heightUnit x.1) hk hl hη hx.2.1)
  · rw [if_neg hx]
    exact bot_le

/-- Sum the boundary cells over all anchors, using a uniform geometric constant. -/
theorem discard_boundary_all (n : ℕ) (H s J0 : ℝ) (hJ0 : 0 ≤ J0) :
    (∑ _i : Fin n, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellBoundary H s x.1 x.2 then (1:ℝ≥0∞) else 0) ≤
      ENNReal.ofReal ((n:ℝ)*115204*(J0+1)) := by
  calc
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (115204*(J0+1)) :=
      Finset.sum_le_sum fun _ _ => boundary_cell_count_uniform H s J0 hJ0
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem long_discard_budget_proof (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) → speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i j e =>
      longPassage p a H s i e ∧ ¬cleanLong p a H s i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*ell p H*(stressJReal p a s)^2) := by
  obtain ⟨Cr,hCr,Nr,hrange⟩ := long_scale_range_strong D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Ci,hCi,hinc⟩ := incidence_count_uniform D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Ce,hCe,hext⟩ := exterior_cell_count D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cq,hCq,hrapid⟩ := rapid_cell_weight D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cf,hCf,Nf,hfast⟩ := fastObs_time_integral D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Ca,hCa,Na,hacc⟩ := accel_clause_count D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cb,hCb,Nb,hbud⟩ := budgets_le_J_sq_log D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cc,hCc,hcost⟩ := FastProofs.excursion_cost_le
  obtain ⟨_,_,Nj,hJbound⟩ := stress_action_bound D Delta sigma B hDelta hD hσ (by linarith) hB
  let Csum := Ca*Cb+4*Ci*115204*(Cr+1)+4*Ci*Ce*(Cr+1)*B+Ci*Cq*Cf*(Cr+1)
  refine ⟨Cc*Csum,2,by dsimp [Csum]; positivity,by norm_num,
    max Nr (max Nf (max Na (max Nb Nj))),?_⟩
  intro n d p a hfix hN ha P H s rho hd hH hs hrho tests htests
  have hNr : Nr ≤ p.N := (le_max_left _ _).trans hN
  have hNf : Nf ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNa : Na ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNb : Nb ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hNj : Nj ≤ p.N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  let L := logScale p.N
  let J := stressJReal p a s
  let l := ell p H
  let η := tentEta p
  let k : ℝ := p.k
  let J0 := Cr*L
  have hL : 1 ≤ L := pressure_logScale_one_le p ha.valid
  have hLp : 0 < L := by linarith
  have hJ0 : 0 ≤ J0 := by dsimp [J0]; positivity
  have hHpos := speed_pos hH
  have hH1 := hH.choose_spec.2.1
  have hl : 0 < l := ell_pos ha H hHpos
  have hη : 0 < η := tentEta_pos ha
  have hk : 0 < k := by have hh := ha.valid.2.1; dsimp [k]; exact_mod_cast (by omega : 0 < p.k)
  have hkJ : k ≤ J := (hJbound p a hfix hNj ha s hs).2.2
  have hJ : 0 < J := hk.trans_le hkJ
  have hnJ : (n:ℝ) ≤ J := (show (n:ℝ) ≤ k by dsimp [k]; exact_mod_cast ha.count).trans hkJ
  have hJ02 : J0+1 ≤ (Cr+1)*L := by dsimp [J0]; nlinarith
  have hL2 : L ≤ L^2 := by nlinarith
  have hB0 := (StressRest.budgets_continuous_nonneg p a ha).2.2.2.1 s hs
  have hBE := hbud p a hfix hNb ha s hs
  let Low (j : ℤ) := (1/2)*Real.sqrt (η/(k*l)) ≤ heightUnit j
  let Qb (_i : Fin n) (j c : ℤ) := Low j ∧ cellBoundary H s j c
  let Qe (i : Fin n) (j c : ℤ) := Low j ∧ cellExterior p a H s i j c
  let Qq (i : Fin n) (j c : ℤ) := cellRapid p a H s i j c
  let PC (Q : Fin n → ℤ → ℤ → Prop) (i j : Fin n) (e : ℝ × ℝ) :=
      retainedExcursion a H s rho i j e ∧ longPassage p a H s i e ∧
      ∃ t ∈ Icc e.1 e.2, Q i (heightIndex (tentHeight p a H s t i))
           (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t)
  let PA (i j : Fin n) (e : ℝ × ℝ) :=
      retainedExcursion a H s rho i j e ∧
        1 < ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖+‖scaledAccel p a H u j‖
  let PD (i j : Fin n) (e : ℝ × ℝ) :=
      retainedExcursion a H s rho i j e ∧ longPassage p a H s i e ∧ ¬cleanLong p a H s i j e
  have hscale (i j : Fin n) (e : ℝ × ℝ) (hij : i < j) (he : retainedExcursion a H s rho i j e)
      (heL : longPassage p a H s i e) (t : ℝ) (ht : t ∈ Icc e.1 e.2) :
      1 ≤ heightIndex (tentHeight p a H s t i) ∧
      ((heightIndex (tentHeight p a H s t i) : ℤ):ℝ) ≤ J0 ∧
      Low (heightIndex (tentHeight p a H s t i)) :=
    hrange p a hfix hNr ha H s rho hH hs hrho i j e hij he heL t ht
  have hinc' (Q : Fin n → ℤ → ℤ → Prop) :
      ENNReal.ofReal l * discardCount (PC Q) ≤ ENNReal.ofReal Ci *
      ∑ i, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Q i x.1 x.2 then
        ENNReal.ofReal (η/(heightUnit x.1)^2) else 0 := by
    rw [discardCount_full]
    have hh := hinc J0 p a ha H s rho hH hs hrho
      (fun i j e hij he hl t ht => ⟨(hscale i j e hij he hl t ht).1,(hscale i j e hij he hl t ht).2.1⟩) Q
    rw [discard_cell_factor H s J0 η Ci hCi.le Q] at hh
    refine le_trans (le_of_eq ?_) hh
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply tsum_congr
    intro e
    by_cases hp : i < j ∧ PC Q i j e
    · rw [if_pos hp,if_pos (show i < j ∧ retainedExcursion a H s rho i j e ∧
        longPassage p a H s i e ∧ ∃ t ∈ Icc e.1 e.2, Q i (heightIndex (tentHeight p a H s t i))
          (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t) from hp)]
    · rw [if_neg hp,if_neg (show ¬ (i < j ∧ retainedExcursion a H s rho i j e ∧
        longPassage p a H s i e ∧ ∃ t ∈ Icc e.1 e.2, Q i (heightIndex (tentHeight p a H s t i))
          (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t)) from hp)]
  have hsplit : discardCount PD ≤ discardCount PA + discardCount (PC Qb) + discardCount (PC Qe) + discardCount (PC Qq) := by
    apply discardCount_split
    intro i j e hij hd
    obtain ⟨he,heL,hclean⟩ := hd
    rcases not_clean_cases p a H s i j e hclean with hA | ⟨t,ht,hbad⟩
    · exact Or.inl ⟨he,hA⟩
    · right
      have hlow := (hscale i j e hij he heL t ht).2.2
      rcases hbad with hb|he'|hq
      · exact Or.inl ⟨he,heL,t,ht,hlow,hb⟩
      · exact Or.inr (Or.inl ⟨he,heL,t,ht,hlow,he'⟩)
      · exact Or.inr (Or.inr ⟨he,heL,t,ht,hq⟩)
  have hA : ENNReal.ofReal l * discardCount PA ≤ ENNReal.ofReal (Ca*Cb*L^2*l*J^2) := by
    have hh := hacc p a hfix hNa ha H s rho hH hs hrho
    have hh' : discardCount PA ≤ ENNReal.ofReal (Ca/H*(budgetB p a s+k*budgetE a s)) := by
      refine le_trans (le_of_eq ?_) hh
      unfold discardCount
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply tsum_congr
      intro e
      by_cases h : PA i j e
      · rw [if_pos h,if_pos (show retainedExcursion a H s rho i j e ∧
          1 < ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖+‖scaledAccel p a H u j‖ from h)]
      · rw [if_neg h,if_neg (show ¬ (retainedExcursion a H s rho i j e ∧
          1 < ∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖+‖scaledAccel p a H u j‖) from h)]
    refine (mul_le_mul_of_nonneg_left hh' bot_le).trans ?_
    rw [← ENNReal.ofReal_mul hl.le]
    apply ENNReal.ofReal_le_ofReal
    have hCaH : Ca/H ≤ Ca := div_le_self hCa.le hH1
    have hBB0 : 0 ≤ budgetB p a s + k*budgetE a s := add_nonneg hB0.2.2.1 (mul_nonneg hk.le hB0.2.2.2)
    calc
      _ ≤ l*(Ca*(Cb*L*J^2)) := by gcongr; exact hBE.2
      _ ≤ _ := by calc
        _ ≤ l*(Ca*(Cb*L^2*J^2)) := by gcongr
        _ = _ := by ring
  have hBbound : ENNReal.ofReal l * discardCount (PC Qb) ≤ ENNReal.ofReal (4*Ci*115204*(Cr+1)*L^2*l*J^2) := by
    refine (hinc' Qb).trans ?_
    have hsmall := discard_cells_small (n := n) H s J0 η k l hk hl hη (fun _ j c => cellBoundary H s j c)
    refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hsmall) bot_le).trans ?_
    · apply Finset.sum_congr rfl
      intro i _
      apply tsum_congr
      intro x
      by_cases hx : prefixCell H s J0 x ∧ Qb i x.1 x.2
      · rw [if_pos hx,if_pos (show prefixCell H s J0 x ∧ Low x.1 ∧ cellBoundary H s x.1 x.2 from hx)]
      · rw [if_neg hx,if_neg (show ¬ (prefixCell H s J0 x ∧ Low x.1 ∧ cellBoundary H s x.1 x.2) from hx)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (discard_boundary_all n H s J0 hJ0) bot_le) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*k*l),← ENNReal.ofReal_mul hCi.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Ci*(4*J*l*(J*115204*((Cr+1)*L))) := by gcongr
      _ ≤ Ci*(4*J*l*(J*115204*((Cr+1)*L^2))) := by gcongr
      _ = _ := by ring
  have hE : ENNReal.ofReal l * discardCount (PC Qe) ≤ ENNReal.ofReal (4*Ci*Ce*(Cr+1)*B*L^2*l*J^2) := by
    refine (hinc' Qe).trans ?_
    have hsmall := discard_cells_small (n := n) H s J0 η k l hk hl hη (cellExterior p a H s)
    refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hsmall) bot_le).trans ?_
    · apply Finset.sum_congr rfl
      intro i _
      apply tsum_congr
      intro x
      by_cases hx : prefixCell H s J0 x ∧ Qe i x.1 x.2
      · rw [if_pos hx,if_pos (show prefixCell H s J0 x ∧ Low x.1 ∧ cellExterior p a H s i x.1 x.2 from hx)]
      · rw [if_neg hx,if_neg (show ¬ (prefixCell H s J0 x ∧ Low x.1 ∧ cellExterior p a H s i x.1 x.2) from hx)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hext p a ha H s J0 hH hs hJ0) bot_le) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*k*l),← ENNReal.ofReal_mul hCi.le]
    apply ENNReal.ofReal_le_ofReal
    have hNn : 0 ≤ budgetE a s := hB0.2.2.2
    have hdiv : Ce*(J0+1)*L*budgetE a s/H ≤ Ce*(J0+1)*L*budgetE a s :=
      div_le_self (by positivity) hH1
    calc
      _ ≤ Ci*(4*k*l*(Ce*(J0+1)*L*budgetE a s)) := by gcongr
      _ ≤ Ci*(4*J*l*(Ce*((Cr+1)*L)*L*(B*J))) := by
        gcongr
        exact hBE.1.trans (mul_le_mul_of_nonneg_left hkJ hB)
      _ = _ := by ring
  have hQ : ENNReal.ofReal l * discardCount (PC Qq) ≤ ENNReal.ofReal (Ci*Cq*Cf*(Cr+1)*L^2*l*J^2) := by
    refine (hinc' Qq).trans ?_
    refine (mul_le_mul_of_nonneg_left (hrapid p a ha H s J0 hH hs hJ0) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul hCi.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Ci*(Cq*((Cr+1)*L)*l*(Cf*J^2)) := by
        have hF0 : 0 ≤ ∫ u in Icc 0 (H*s), ∑ i, fastObsM a H u i :=
          integral_nonneg fun u => Finset.sum_nonneg fun i _ => by
            unfold fastObsM
            exact Finset.sum_nonneg fun j _ => Real.rpow_nonneg (by linarith [scaledR_nonneg a H u i j]) _
        gcongr
        exact hfast p a hfix hNf ha H s hH hs
      _ ≤ Ci*(Cq*((Cr+1)*L^2)*l*(Cf*J^2)) := by gcongr
      _ = _ := by ring
  have htotal : ENNReal.ofReal l * discardCount PD ≤ ENNReal.ofReal (Csum*L^2*l*J^2) := by
    refine (mul_le_mul_of_nonneg_left hsplit bot_le).trans ?_
    simp only [mul_add]
    refine (add_le_add (add_le_add (add_le_add hA hBbound) hE) hQ).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [Csum]
    ring_nf
    exact le_rfl
  have hc := levelBudget_le_count p a P H s rho Cc tests
    (fun i j e => longPassage p a H s i e ∧ ¬cleanLong p a H s i j e) (by linarith)
    (fun i j e hij => hcost p a ha P H s rho hH tests htests i j e hij.ne)
  refine hc.trans ?_
  refine le_trans (le_of_eq (show _ = ENNReal.ofReal (l*Cc)*discardCount PD from ?_)) ?_
  · congr 1
    unfold discardCount
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply tsum_congr
    intro e
    by_cases h : PD i j e
    · rw [if_pos (show retainedExcursion a H s rho i j e ∧
        (fun i j e => longPassage p a H s i e ∧ ¬cleanLong p a H s i j e) i j e from h),if_pos h]
    · rw [if_neg (show ¬ (retainedExcursion a H s rho i j e ∧
        (fun i j e => longPassage p a H s i e ∧ ¬cleanLong p a H s i j e) i j e) from h),if_neg h]
  rw [ENNReal.ofReal_mul hl.le,mul_comm (ENNReal.ofReal l) (ENNReal.ofReal Cc),mul_assoc]
  refine (mul_le_mul_of_nonneg_left htotal bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ Cc),Real.rpow_two]
  apply ENNReal.ofReal_le_ofReal
  dsimp [L,l,J]
  ring_nf <;> exact le_rfl

end RepulsiveChaos
