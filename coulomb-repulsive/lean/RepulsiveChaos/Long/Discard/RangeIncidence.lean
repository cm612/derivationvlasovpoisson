module
public import RepulsiveChaos.Long.Discard.Cells
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
/-- DB0 with the lower height bound needed for DB3. -/
theorem long_scale_range_strong (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
    ∀ t ∈ Icc e.1 e.2, 1 ≤ heightIndex (tentHeight p a H s t i) ∧
      ((heightIndex (tentHeight p a H s t i) : ℤ) : ℝ) ≤ C * logScale p.N ∧
      (1/2) * Real.sqrt (tentEta p/(p.k*ell p H)) ≤ heightUnit (heightIndex (tentHeight p a H s t i)) := by
  obtain ⟨N,hN⟩ := LongEnd.log_power_absorb 8 (Delta/2) (by positivity)
  have hpow : Tendsto (fun N : ℕ => (N:ℝ)^(Delta/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < Delta/2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hpow.eventually_ge_atTop 4)
  refine ⟨(Real.log 1600 + 2*D)/Real.log 2,by positivity,max N M,?_⟩
  intro n p a hp hNM ha H s rho hH hs hrho i j e hij he hl t ht
  have hL := pressure_logScale_one_le p ha.valid
  have hLp : 0 < logScale p.N := by linarith
  obtain ⟨hN2,hk1,_,_,_,_,_,hlam,_,hKT,hkl⟩ := ha.valid
  have hNpos : (0:ℝ) < p.N := by exact_mod_cast (by omega : 0 < p.N)
  have hKpos : (0:ℝ) < p.k := by exact_mod_cast (by omega : 0 < p.k)
  have hHpos := speed_pos hH
  obtain ⟨hJ,hJdef,hH1,hH8⟩ := hH
  have hell := ell_pos ha H hHpos
  have hη := tentEta_pos ha
  have hh := tent_height_facts p a ha H s ⟨hJ,hJdef,hH1,hH8⟩ hs i
  have hlow := (hh.2 t).1
  have helam : ell p H ≤ p.lam := by
    unfold ell
    exact div_le_self hlam.le (by nlinarith)
  have hkell : (p.k:ℝ)*ell p H ≤ (p.N:ℝ)^(-Delta) := by
    rw [hp.2.1] at hkl
    exact (mul_le_mul_of_nonneg_left helam hKpos.le).trans hkl
  have hLpow := hN p.N ((le_max_left _ _).trans hNM)
  have hNpow := hM p.N ((le_max_right _ _).trans hNM)
  have hprod : logScale p.N ^ (8:ℝ) * ((p.k:ℝ)*ell p H) ≤ 1/4 := by
    calc
      _ ≤ (p.N:ℝ)^(Delta/2) * (p.N:ℝ)^(-Delta) := mul_le_mul hLpow hkell (by positivity) (by positivity)
      _ = ((p.N:ℝ)^(Delta/2))⁻¹ := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_neg hNpos.le]
        congr 1
        ring
      _ ≤ 1/4 := by
        rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
        linarith
  have hsqrt4 : 4 ≤ tentEta p/((p.k:ℝ)*ell p H) := by
    unfold tentEta
    rw [show (-8:ℝ) = -(8:ℝ) by norm_num,Real.rpow_neg hLp.le]
    rw [le_div_iff₀ (by positivity),inv_eq_one_div,le_div_iff₀ (by positivity)]
    nlinarith
  have hsqrt2 : 2 ≤ Real.sqrt (tentEta p/((p.k:ℝ)*ell p H)) := by
    calc
      2 = Real.sqrt 4 := by rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2:ℝ))]
      _ ≤ _ := Real.sqrt_le_sqrt hsqrt4
  have hh2 : 2 ≤ tentHeight p a H s t i := hsqrt2.trans hlow
  have hhpos : 0 < tentHeight p a H s t i := by linarith
  have hd := inc_longPassage_len hh.1 hl t ht
  obtain ⟨he1,_,he2,_⟩ := lof_retained hrho he
  have hT : p.T ≤ (p.N:ℝ)^D := by rw [hp.1] at hKT; linarith
  have hH8' : H ≤ 8*(p.N:ℝ)^D := by simpa [hp.1] using hH8
  have hst : H*s ≤ 8*(p.N:ℝ)^D*(p.N:ℝ)^D :=
    mul_le_mul hH8' (hs.2.trans hT) hs.1 (by positivity)
  have hheight : tentHeight p a H s t i ≤ 1600*(p.N:ℝ)^(2*D) := by
    rw [show 2*D=D+D by ring,Real.rpow_add hNpos]
    nlinarith
  refine ⟨?_,?_,?_⟩
  · unfold heightIndex
    apply Int.le_floor.mpr
    push_cast
    rw [le_div_iff₀ (Real.log_pos one_lt_two)]
    simpa using Real.log_le_log (by norm_num : 0 < (2:ℝ)) hh2
  · unfold heightIndex
    apply (Int.floor_le _).trans
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    have hlog := Real.log_le_log hhpos hheight
    rw [Real.log_mul (by norm_num : (1600:ℝ) ≠ 0) (by positivity : (p.N:ℝ)^(2*D) ≠ 0),Real.log_rpow hNpos] at hlog
    have hlogN : Real.log (p.N:ℝ) ≤ logScale p.N := by
      unfold logScale
      exact Real.log_le_log hNpos (by linarith)
    have hlog16 : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
    calc
      _ ≤ Real.log 1600 + 2*D*Real.log (p.N:ℝ) := hlog
      _ ≤ (Real.log 1600 + 2*D)*logScale p.N := by nlinarith
      _ = _ := by field_simp
  · have hu := norm_height_lt _ hhpos.le
    linarith

/-- (DB2) Incidence counting (from `observation_incidence`): for any family of predicates `Pred i jS c`,
`ofReal ell * ∑_i ∑_j ∑'_e [i<j ∧ retained ∧ long ∧ ∃ t ∈ e, Pred i (heightIndex h(t)) (longCellIndex U t)] ≤
 ∑_i ∑'_{x : ℤ×ℤ} [prefixCell H s J0 x ∧ Pred i x.1 x.2] · ofReal (C η / U_x²)`, provided `J0` bounds the scale range (`long_scale_range`).
Union bound over `x`, the cell of any `t ∈ e ⊆ [0,Hs]` meets the prefix, `ell · (C η/(ell U²)) = C η/U²`. -/
theorem incidence_count_uniform (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J0 : ℝ), ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    (∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      ∀ t ∈ Icc e.1 e.2, 1 ≤ heightIndex (tentHeight p a H s t i) ∧
        ((heightIndex (tentHeight p a H s t i) : ℤ) : ℝ) ≤ J0) →
    ∀ Pred : Fin n → ℤ → ℤ → Prop,
      ENNReal.ofReal (ell p H) * ∑ i, ∑ j, ∑' e : ℝ × ℝ,
        (if i < j ∧ retainedExcursion a H s rho i j e ∧ longPassage p a H s i e ∧
          (∃ t ∈ Icc e.1 e.2, Pred i (heightIndex (tentHeight p a H s t i))
            (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t)) then (1 : ℝ≥0∞) else 0) ≤
      ∑ i, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Pred i x.1 x.2 then
        ENNReal.ofReal (C * tentEta p / (heightUnit x.1) ^ 2) else 0 := by
  obtain ⟨C,hC,hinc⟩ := observation_incidence
  refine ⟨C,hC,?_⟩
  intro J0 n p a ha H s rho hH hs hrho hsc Pred
  have hell := ell_pos ha H (speed_pos hH)
  let F (i j : Fin n) (e : ℝ × ℝ) (x : ℤ × ℤ) : ℝ≥0∞ :=
    if (prefixCell H s J0 x ∧ Pred i x.1 x.2) ∧ i < j ∧
       retainedExcursion a H s rho i j e ∧ longPassage p a H s i e ∧
       (∃ t ∈ Icc e.1 e.2, heightIndex (tentHeight p a H s t i)=x.1 ∧
         longCellIndex (heightUnit x.1) t=x.2) then 1 else 0
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hpoint (j : Fin n) (e : ℝ × ℝ) :
      (if i < j ∧ retainedExcursion a H s rho i j e ∧ longPassage p a H s i e ∧
        (∃ t ∈ Icc e.1 e.2, Pred i (heightIndex (tentHeight p a H s t i))
          (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t))
        then (1:ℝ≥0∞) else 0) ≤ ∑' x, F i j e x := by
    split_ifs with h
    · obtain ⟨hij,he,hl,t,ht,hP⟩ := h
      let jS := heightIndex (tentHeight p a H s t i)
      let c := longCellIndex (heightUnit jS) t
      have hscale := hsc i j e hij he hl t ht
      have hcore := norm_cell_bounds (heightUnit jS) t (by unfold heightUnit; positivity)
      obtain ⟨he1,_,he2,_⟩ := lof_retained hrho he
      have hpref : prefixCell H s J0 (jS,c) :=
        ⟨hscale.1,hscale.2,⟨t,hcore,⟨he1.trans ht.1,ht.2.trans he2⟩⟩⟩
      have hF : F i j e (jS,c) = 1 := by
        dsimp [F]
        rw [if_pos]
        exact ⟨⟨hpref,hP⟩,hij,he,hl,t,ht,rfl,rfl⟩
      rw [← hF]
      exact ENNReal.le_tsum (jS,c)
    · exact bot_le
  calc
    _ ≤ ENNReal.ofReal (ell p H) * ∑ j, ∑' e, ∑' x, F i j e x := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ENNReal.tsum_le_tsum (hpoint j)) bot_le
    _ = ∑' x, ENNReal.ofReal (ell p H) * ∑ j, ∑' e, F i j e x := by
      simp only [Finset.mul_sum,← ENNReal.tsum_mul_left]
      have hswap (g : Fin n → ℝ × ℝ → ℤ × ℤ → ℝ≥0∞) :
          (∑ j, ∑' e, ∑' x, g j e x) = ∑' x, ∑ j, ∑' e, g j e x := by
        calc
          _ = ∑' j : Fin n, ∑' e : ℝ × ℝ, ∑' x : ℤ × ℤ, g j e x := by rw [tsum_fintype]
          _ = ∑' j : Fin n, ∑' x : ℤ × ℤ, ∑' e : ℝ × ℝ, g j e x := by
            congr 1
            funext j
            exact ENNReal.tsum_comm
          _ = ∑' x : ℤ × ℤ, ∑' j : Fin n, ∑' e : ℝ × ℝ, g j e x := ENNReal.tsum_comm
          _ = _ := by simp_rw [tsum_fintype]
      exact hswap _
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro x
      by_cases h : prefixCell H s J0 x ∧ Pred i x.1 x.2
      · rw [if_pos h]
        dsimp [F]
        simp only [h,true_and]
        calc
          _ ≤ ENNReal.ofReal (ell p H) * ENNReal.ofReal (C*tentEta p/(ell p H*(heightUnit x.1)^2)) :=
            mul_le_mul_of_nonneg_left (hinc p a ha H s rho hH hs hrho i x.1 x.2) bot_le
          _ = _ := by
            rw [← ENNReal.ofReal_mul hell.le]
            congr 1
            have hU : 0 < heightUnit x.1 := by unfold heightUnit; positivity
            field_simp
      · simp [F,h]

theorem incidence_count (D Delta sigma B J0 : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    (∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      ∀ t ∈ Icc e.1 e.2, 1 ≤ heightIndex (tentHeight p a H s t i) ∧
        ((heightIndex (tentHeight p a H s t i) : ℤ) : ℝ) ≤ J0) →
    ∀ Pred : Fin n → ℤ → ℤ → Prop,
      ENNReal.ofReal (ell p H) * ∑ i, ∑ j, ∑' e : ℝ × ℝ,
        (if i < j ∧ retainedExcursion a H s rho i j e ∧ longPassage p a H s i e ∧
          (∃ t ∈ Icc e.1 e.2, Pred i (heightIndex (tentHeight p a H s t i))
            (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t)) then (1 : ℝ≥0∞) else 0) ≤
      ∑ i, ∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ Pred i x.1 x.2 then
        ENNReal.ofReal (C * tentEta p / (heightUnit x.1) ^ 2) else 0 := by
  obtain ⟨C,hC,h⟩ := incidence_count_uniform D Delta sigma B hD hDelta hσ hσ' hB
  exact ⟨C,hC,h J0⟩

/-- A geometric count of the extended intervals containing a fixed time. -/
theorem cell_window (j : ℤ) (u : ℝ) (c : ℤ)
    (hu : u ∈ longCellExtended (heightUnit j) c) :
    ⌊u/cellLength (heightUnit j)⌋ - 38401 ≤ c ∧ c ≤ ⌊u/cellLength (heightUnit j)⌋ + 38400 := by
  set U := heightUnit j
  set k := cellLength U
  have hU : 0 < U := by unfold U heightUnit; positivity
  have hk : k = U/12800 := by unfold k cellLength longTheta; ring
  have hkpos : 0 < k := by rw [hk]; positivity
  have h38 : 38400*k = 3*U := by rw [hk]; ring
  change (c:ℝ)*k-3*U ≤ u ∧ u ≤ ((c:ℝ)+1)*k+3*U at hu
  have hl : (c:ℝ)-38400 ≤ u/k := by
    rw [le_div_iff₀ hkpos]
    linarith [hu.1]
  have hh : u/k ≤ (c:ℝ)+38401 := by
    rw [div_le_iff₀ hkpos]
    linarith [hu.2]
  have hf := Int.floor_le (u/k)
  have hf' := Int.lt_floor_add_one (u/k)
  constructor
  · have h : ((⌊u/k⌋ - 38401 : ℤ):ℝ) ≤ c := by push_cast; linarith
    exact_mod_cast h
  · have h : (c:ℝ) < ((⌊u/k⌋ + 38400 + 1 : ℤ):ℝ) := by push_cast; linarith
    have hc : c < ⌊u/k⌋ + 38400 + 1 := by exact_mod_cast h
    omega

/-- A boundary cell meeting the prefix lies within a fixed window of either endpoint. -/
theorem boundary_cell_window (H s J0 : ℝ) (j c : ℤ)
    (hp : prefixCell H s J0 (j,c)) (hb : cellBoundary H s j c) :
    c ∈ Finset.Icc (-1:ℤ) 38400 ∪ Finset.Icc (⌊H*s/cellLength (heightUnit j)⌋-38401)
      (⌊H*s/cellLength (heightUnit j)⌋+38400) := by
  set U := heightUnit j
  set k := cellLength U
  have hU : 0 < U := by unfold U heightUnit; positivity
  have hk : k = U/12800 := by unfold k cellLength longTheta; ring
  have hkpos : 0 < k := by rw [hk]; positivity
  have h38 : 38400*k = 3*U := by rw [hk]; ring
  obtain ⟨_,_,t,ht,htp⟩ := hp
  change (c:ℝ)*k ≤ t ∧ t < ((c:ℝ)+1)*k at ht
  obtain ⟨ht0,htH⟩ := htp
  have h1 : (-1:ℝ) < c := by
    by_contra! h
    have h' := mul_nonpos_of_nonpos_of_nonneg (show (c:ℝ)+1 ≤ 0 by linarith) hkpos.le
    linarith [ht.2]
  have h2 : c ≤ ⌊H*s/k⌋ := by
    apply Int.le_floor.mpr
    rw [le_div_iff₀ hkpos]
    exact ht.1.trans htH
  by_cases hl : 0 ≤ (c:ℝ)*k-3*U
  · have hr : H*s < ((c:ℝ)+1)*k+3*U := by
      by_contra! hn
      apply hb
      intro u hu
      change (c:ℝ)*k-3*U ≤ u ∧ u ≤ ((c:ℝ)+1)*k+3*U at hu
      exact ⟨hl.trans hu.1,hu.2.trans hn⟩
    have hdiv : H*s/k < (c:ℝ)+38401 := by
      rw [div_lt_iff₀ hkpos]
      linarith
    have hf := Int.floor_le (H*s/k)
    have hlow : ((⌊H*s/k⌋-38401 : ℤ):ℝ) ≤ c := by push_cast; linarith
    apply Finset.mem_union.mpr
    right
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast hlow,by omega⟩
  · have hcu : (c:ℝ) < 38400 := by
      by_contra! hc
      have hh := mul_le_mul_of_nonneg_right hc hkpos.le
      linarith
    have hl' : (-1:ℤ) ≤ c := by exact_mod_cast h1.le
    have hu' : c ≤ (38400:ℤ) := by exact_mod_cast hcu.le
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨hl',hu'⟩))

/-- DB4: the number of boundary cells is linear in the number of scales. -/
theorem boundary_cell_count_uniform (H s J0 : ℝ) (hJ0 : 0 ≤ J0) :
    (∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellBoundary H s x.1 x.2 then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (115204 * (J0 + 1)) := by
  rw [ENNReal.tsum_prod']
  let js : Finset ℤ := Finset.Icc 1 ⌊J0⌋
  rw [tsum_eq_sum (s := js)]
  swap
  · intro j hj
    apply ENNReal.tsum_eq_zero.mpr
    intro c
    apply if_neg
    intro h
    apply hj
    exact Finset.mem_Icc.mpr ⟨h.1.1,Int.le_floor.mpr h.1.2.1⟩
  have hper (j : ℤ) : (∑' c : ℤ, if prefixCell H s J0 (j,c) ∧ cellBoundary H s j c then (1:ℝ≥0∞) else 0) ≤ 115204 := by
    let cs := Finset.Icc (-1:ℤ) 38400 ∪ Finset.Icc (⌊H*s/cellLength (heightUnit j)⌋-38401)
      (⌊H*s/cellLength (heightUnit j)⌋+38400)
    rw [tsum_eq_sum (s := cs)]
    swap
    · intro c hc
      exact if_neg (fun h => hc (boundary_cell_window H s J0 j c h.1 h.2))
    calc
      _ ≤ ∑ c ∈ cs, (1:ℝ≥0∞) := Finset.sum_le_sum (fun c hc => by split_ifs <;> simp)
      _ = cs.card := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      _ ≤ _ := by
        have hh := Finset.card_union_le (Finset.Icc (-1:ℤ) 38400)
           (Finset.Icc (⌊H*s/cellLength (heightUnit j)⌋-38401)
             (⌊H*s/cellLength (heightUnit j)⌋+38400))
        rw [Int.card_Icc,Int.card_Icc] at hh
        exact_mod_cast (show cs.card ≤ 115204 by unfold cs; omega)
  calc
    _ ≤ ∑ j ∈ js, (115204:ℝ≥0∞) := Finset.sum_le_sum (fun j _ => hper j)
    _ = (js.card:ℝ≥0∞)*115204 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hc : (js.card:ℝ) ≤ J0+1 := by
        unfold js
        rw [Int.card_Icc]
        have hf := Int.floor_le J0
        have hf0 : 0 ≤ ⌊J0⌋ := Int.floor_nonneg.mpr hJ0
        rw [show ⌊J0⌋ + 1 - 1 = ⌊J0⌋ by omega,← Int.cast_natCast,Int.toNat_of_nonneg hf0]
        linarith
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

theorem boundary_cell_count (H s J0 : ℝ) (hJ0 : 0 ≤ J0) :
    ∃ C0 : ℝ, 0 < C0 ∧ (∑' x : ℤ × ℤ, if prefixCell H s J0 x ∧ cellBoundary H s x.1 x.2 then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (C0 * (J0 + 1)) :=
  ⟨115204,by norm_num,boundary_cell_count_uniform H s J0 hJ0⟩

end RepulsiveChaos
