module
public import RepulsiveChaos.Setting.Basic

@[expose] public section
namespace RepulsiveChaos

/-- Exactly the definitional expansion of the public PowerSmall predicate;
kept here to avoid an import cycle with the statement wrapper. -/
def RawPowerSmall (f g : ℕ → ℝ) : Prop :=
  ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    0 ≤ f N ∧ 0 ≤ g N ∧ f N ≤ C * (N : ℝ)^(-γ) * g N

private theorem nat_base_pos (N : ℕ) (hN : 1 ≤ N) : 0 < (N:ℝ) := by
  exact_mod_cast (show 0 < N by omega)

private theorem nat_base_one (N : ℕ) (hN : 1 ≤ N) : 1 ≤ (N:ℝ) := by
  exact_mod_cast hN

private theorem small_of_powers {f g : ℕ → ℝ} (a b : ℝ) (hab : a < b)
    (hf : ∀ N ≥ 1, f N=(N:ℝ)^a) (hg : ∀ N ≥ 1, g N=(N:ℝ)^b) :
    RawPowerSmall f g := by
  refine ⟨b-a,1,sub_pos.mpr hab,by norm_num,1,?_⟩
  intro N hN
  have hx := nat_base_pos N hN
  rw [hf N hN,hg N hN,one_mul,← Real.rpow_add hx]
  have he : -(b-a)+b=a := by ring
  rw [he]
  exact ⟨Real.rpow_nonneg hx.le _,Real.rpow_nonneg hx.le _,le_rfl⟩

private theorem small_add {f g h : ℕ → ℝ} (hf : RawPowerSmall f h)
    (hg : RawPowerSmall g h) : RawPowerSmall (fun N => f N+g N) h := by
  obtain ⟨γ,C,hγ,hC,N₀,hf⟩ := hf
  obtain ⟨η,A,hη,hA,M₀,hg⟩ := hg
  refine ⟨min γ η,C+A,lt_min hγ hη,add_nonneg hC hA,max 1 (max N₀ M₀),?_⟩
  intro N hN
  have h1 : 1 ≤ N := le_trans (le_max_left ..) hN
  obtain ⟨hf0,hh0,hf⟩ := hf N (by omega)
  obtain ⟨hg0,_,hg⟩ := hg N (by omega)
  have hx := nat_base_one N h1
  have hγ' : (N:ℝ)^(-γ) ≤ (N:ℝ)^(-min γ η) :=
    Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_left _ _))
  have hη' : (N:ℝ)^(-η) ≤ (N:ℝ)^(-min γ η) :=
    Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_right _ _))
  refine ⟨add_nonneg hf0 hg0,hh0,?_⟩
  calc
    f N+g N ≤ C*(N:ℝ)^(-γ)*h N+A*(N:ℝ)^(-η)*h N := add_le_add hf hg
    _ ≤ C*(N:ℝ)^(-min γ η)*h N+A*(N:ℝ)^(-min γ η)*h N :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ' hC) hh0)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη' hA) hh0)
    _ = (C+A)*(N:ℝ)^(-min γ η)*h N := by ring

private theorem charge_power (N : ℕ) (hN : 1 ≤ N) : charge N=(N:ℝ)^(-1:ℝ) := by
  rw [charge, Real.rpow_neg (nat_base_pos N hN).le, Real.rpow_one]

private theorem scatter_power (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    scatterS δ N=(N:ℝ)^(-1/6-δ/2) := by
  have hx := nat_base_pos N hN
  rw [scatterS, charge_power N hN,coreRadius,Real.sqrt_eq_rpow,← Real.rpow_sub hx,
    ← Real.rpow_mul hx.le]
  congr 1
  ring

private theorem coreM_power (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    coreM δ N=(N:ℝ)^(1/3-2*δ) := by
  have hx := nat_base_pos N hN
  rw [coreM,charge_power N hN,coreRadius,← Real.rpow_mul_natCast hx.le,← Real.rpow_sub hx]
  congr 1
  ring

private theorem blockH_power (N : ℕ) (hN : 1 ≤ N) :
    blockH N=(N:ℝ)^(-1/6:ℝ) := by
  rw [blockH,spacingD,Real.sqrt_eq_rpow,← Real.rpow_mul (nat_base_pos N hN).le]
  congr 1
  ring

private theorem localLambda_power (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    localLambda δ N=(N:ℝ)^(-1/6-49*δ/50) := by
  have hx := nat_base_pos N hN
  rw [localLambda,scatter_power δ N hN,bumpW,← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_mul_natCast hx.le,← Real.rpow_sub hx]
  congr 1
  push_cast
  ring

private theorem localTime_power (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    localTime δ N=(N:ℝ)^(5/12-101*δ/100) := by
  have hx := nat_base_pos N hN
  rw [localTime,blockH_power N hN,bumpW,coreRadius,← Real.rpow_add hx,← Real.rpow_sub hx]
  congr 1
  ring

private theorem base_mul_power (x a : ℝ) (hx : 0 < x) : x*x^a=x^(1+a) := by
  rw [Real.rpow_add hx, Real.rpow_one]

local macro "scale_eq" : tactic =>
  `(tactic| (
    intro N hN
    have hx := nat_base_pos N hN
    try simp only [likelihoodScale,spacingD,radiusR,avgTau,bumpW,charge_power N hN,
      scatter_power _ N hN,coreM_power _ N hN,blockH_power N hN,coreRadius,
      localLambda_power _ N hN,localTime_power _ N hN,Real.sqrt_eq_rpow]
    all_goals repeat first
      | rw [← Real.rpow_mul_natCast hx.le]
      | rw [← Real.rpow_add hx]
      | rw [← Real.rpow_sub hx]
      | rw [← Real.rpow_mul hx.le]
      | rw [base_mul_power _ _ hx]
    all_goals first | rfl | (simp; done) | (congr 1 <;> norm_num <;> ring)))

theorem primary_scale_gaps_proof (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    RawPowerSmall (fun N => likelihoodScale δ N ^ 2 * spacingD N) (fun _ => 1) ∧
    RawPowerSmall (fun N => scatterS δ N ^ 2 + avgTau δ N * radiusR δ N) spacingD ∧
    RawPowerSmall (radiusR δ) (fun N => likelihoodScale δ N * spacingD N) ∧
    RawPowerSmall (fun _ => 1) (fun N => likelihoodScale δ N * avgTau δ N) ∧
    RawPowerSmall (fun N => likelihoodScale δ N * scatterS δ N ^ 2) (avgTau δ) ∧
    RawPowerSmall (fun N => avgTau δ N * spacingD N) (fun N => radiusR δ N ^ 2) ∧
    RawPowerSmall (fun N => coreM δ N * avgTau δ N ^ 3 + avgTau δ N ^ 4)
      (fun N => likelihoodScale δ N * spacingD N) ∧
    RawPowerSmall (fun N => coreM δ N * avgTau δ N + avgTau δ N ^ 2 +
      avgTau δ N ^ 3 / coreRadius δ N) (likelihoodScale δ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply small_of_powers (0+(-1/4)*δ) (0:ℝ) <;> first | linarith | scale_eq
  · apply small_add
    · apply small_of_powers (-1/3+(-1)*δ) (-1/3:ℝ) <;> first | linarith | scale_eq
    · apply small_of_powers (-1/3+(-1/12)*δ) (-1/3:ℝ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/6+(-1/4)*δ) (-1/6+(-1/8)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (0:ℝ) (0+(1/24)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/6+(-9/8)*δ) (-1/6+(1/6)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/2+(1/6)*δ) (-1/3+(-1/2)*δ) <;> first | linarith | scale_eq
  · apply small_add
    · apply small_of_powers (-1/6+(-3/2)*δ) (-1/6+(-1/8)*δ) <;> first | linarith | scale_eq
    · apply small_of_powers (-2/3+(2/3)*δ) (-1/6+(-1/8)*δ) <;> first | linarith | scale_eq
  · apply small_add
    · apply small_add
      · apply small_of_powers (1/6+(-11/6)*δ) (1/6+(-1/8)*δ) <;> first | linarith | scale_eq
      · apply small_of_powers (-1/3+(1/3)*δ) (1/6+(-1/8)*δ) <;> first | linarith | scale_eq
    · apply small_of_powers (1/6+(-1/2)*δ) (1/6+(-1/8)*δ) <;> first | linarith | scale_eq

theorem secondary_scale_gaps_proof (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    RawPowerSmall (fun N => Real.sqrt (likelihoodScale δ N * charge N * avgTau δ N ^ 3 /
      radiusR δ N ^ 2)) (fun N => likelihoodScale δ N * coreRadius δ N) ∧
    RawPowerSmall (fun N => likelihoodScale δ N * charge N)
      (fun N => avgTau δ N * radiusR δ N ^ 2) ∧
    RawPowerSmall (fun N => charge N * avgTau δ N)
      (fun N => radiusR δ N ^ 2 * coreRadius δ N) ∧
    RawPowerSmall (fun N => (N : ℝ) * likelihoodScale δ N * avgTau δ N ^ 4)
      (fun N => coreM δ N ^ 2) ∧
    RawPowerSmall (fun N => likelihoodScale δ N * avgTau δ N ^ 2) (coreM δ) ∧
    RawPowerSmall (fun N => spacingD N ^ 2)
      (fun N => likelihoodScale δ N * coreRadius δ N) ∧
    RawPowerSmall (fun N => spacingD N / likelihoodScale δ N)
      (fun N => charge N ^ 2 * spacingD N ^ 3 / coreRadius δ N ^ 5) ∧
    RawPowerSmall (fun N => likelihoodScale δ N ^ 2 * scatterS δ N ^ 2) (fun _ => 1) ∧
    RawPowerSmall (fun N => avgTau δ N * spacingD N / radiusR δ N)
      (fun N => likelihoodScale δ N * spacingD N) ∧
    RawPowerSmall (fun N => bumpW δ N ^ 2) blockH ∧
    RawPowerSmall blockH (bumpW δ) ∧ RawPowerSmall (scatterS δ) (bumpW δ) ∧
    RawPowerSmall (fun N => scatterS δ N ^ 2) (fun N => bumpW δ N * blockH N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply small_of_powers (-1/2+(7/16)*δ) (-1/2+(7/8)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-5/6+(-1/8)*δ) (-1/2+(-1/3)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-7/6+(1/6)*δ) (-1+(1/2)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (1/2+(13/24)*δ) (2/3+(-4)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/6+(5/24)*δ) (1/3+(-2)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-2/3:ℝ) (-1/2+(7/8)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/2+(1/8)*δ) (1/3+(-5)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (0+(-5/4)*δ) (0:ℝ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/3+(5/12)*δ) (-1/6+(-1/8)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/6+(-1/50)*δ) (-1/6:ℝ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/6:ℝ) (-1/12+(-1/100)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/6+(-1/2)*δ) (-1/12+(-1/100)*δ) <;> first | linarith | scale_eq
  · apply small_of_powers (-1/3+(-1)*δ) (-1/4+(-1/100)*δ) <;> first | linarith | scale_eq

theorem log_power_small_proof (k : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → logScale N ^ k ≤ C * (N : ℝ) ^ γ := by
  cases k with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro N hN
    simpa using Real.one_le_rpow (nat_base_one N hN) hγ.le
  | succ k =>
    let a : ℝ := γ/(k.succ:ℝ)
    have hk : 0 < (k.succ:ℝ) := by positivity
    have ha : 0 < a := div_pos hγ hk
    refine ⟨((2:ℝ)^a/a)^k.succ, pow_pos (div_pos (by positivity) ha) _,?_⟩
    intro N hN
    have hx := nat_base_pos N hN
    have h1 := nat_base_one N hN
    have h2 : 1 ≤ 2*(N:ℝ) := by linarith
    have hpos : 0 < 2*(N:ℝ) := by positivity
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos a)
    rw [Real.log_rpow hpos] at hl
    have hlog : logScale N ≤ (2*(N:ℝ))^a/a := by
      apply (le_div_iff₀ ha).2
      unfold logScale
      linarith
    have hlog0 : 0 ≤ logScale N := Real.log_nonneg h2
    calc
      logScale N^k.succ ≤ ((2*(N:ℝ))^a/a)^k.succ := pow_le_pow_left₀ hlog0 hlog _
      _ = ((2:ℝ)^a/a)^k.succ*(N:ℝ)^γ := by
        rw [Real.mul_rpow (by norm_num) hx.le]
        rw [show (2:ℝ)^a*(N:ℝ)^a/a = ((2:ℝ)^a/a)*(N:ℝ)^a by ring,
          mul_pow,← Real.rpow_mul_natCast hx.le]
        have hga : a*(k.succ:ℝ)=γ := by
          dsimp [a]
          field_simp
        rw [hga]

private theorem eventual_power_ge (C a : ℝ) (hC : 0 ≤ C) (ha : 0 < a) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, C ≤ (N:ℝ)^a := by
  refine ⟨max 1 ⌈C^a⁻¹⌉₊,le_max_left _ _,?_⟩
  intro N hN
  have hc : ⌈C^a⁻¹⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hc' : C^a⁻¹ ≤ (N:ℝ) := (Nat.ceil_le).1 hc
  calc
    C = (C^a⁻¹)^a := (Real.rpow_inv_rpow hC ha.ne').symm
    _ ≤ (N:ℝ)^a := Real.rpow_le_rpow (Real.rpow_nonneg hC _) hc' ha.le

theorem block_scale_gaps_proof (δ σ Cstar : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hC : 0 < Cstar) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((Nat.ceil (Cstar * likelihoodScale δ N)) : ℝ) * localLambda δ N ≤
        (N : ℝ) ^ (-δ) ∧
      localTime δ N ≤ (N : ℝ) ^ (5/12 : ℝ) ∧
      (Nat.ceil (Cstar * likelihoodScale δ N) : ℝ) ≤ localTime δ N ∧
      (N : ℝ) ^ (σ/2) ≤ (N : ℝ) ^ (δ/4) := by
  let a : ℝ := 1/6-δ/8
  let b : ℝ := -1/6-49*δ/50
  let t : ℝ := 5/12-101*δ/100
  let g₁ : ℝ := 21*δ/200
  let g₂ : ℝ := 1/4-177*δ/200
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hg₁ : 0 < g₁ := by dsimp [g₁]; positivity
  have hg₂ : 0 < g₂ := by dsimp [g₂]; linarith
  obtain ⟨N₁,hN₁,h₁⟩ := eventual_power_ge (Cstar+1) g₁ (by positivity) hg₁
  obtain ⟨N₂,hN₂,h₂⟩ := eventual_power_ge (Cstar+1) g₂ (by positivity) hg₂
  refine ⟨max N₁ N₂,?_⟩
  intro N hN
  have h1 : 1 ≤ N := by omega
  have hx := nat_base_pos N h1
  have hx1 := nat_base_one N h1
  have hp : likelihoodScale δ N=(N:ℝ)^a := rfl
  have hl : localLambda δ N=(N:ℝ)^b := localLambda_power δ N h1
  have ht : localTime δ N=(N:ℝ)^t := localTime_power δ N h1
  have hc0 : 0 ≤ Cstar*likelihoodScale δ N := by rw [hp]; positivity
  have hp1 : 1 ≤ (N:ℝ)^a := Real.one_le_rpow hx1 ha
  have hceil : (Nat.ceil (Cstar*likelihoodScale δ N):ℝ) ≤ (Cstar+1)*(N:ℝ)^a := by
    calc
      (Nat.ceil (Cstar*likelihoodScale δ N):ℝ) ≤ Cstar*likelihoodScale δ N+1 :=
        le_of_lt (Nat.ceil_lt_add_one hc0)
      _ = Cstar*(N:ℝ)^a+1 := by rw [hp]
      _ ≤ (Cstar+1)*(N:ℝ)^a := by linarith
  have hg1 : Cstar+1 ≤ (N:ℝ)^g₁ := h₁ N (by omega)
  have hg2 : Cstar+1 ≤ (N:ℝ)^g₂ := h₂ N (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hl]
    calc
      (Nat.ceil (Cstar*likelihoodScale δ N):ℝ)*(N:ℝ)^b ≤
        (Cstar+1)*(N:ℝ)^a*(N:ℝ)^b := mul_le_mul_of_nonneg_right hceil (by positivity)
      _ ≤ (N:ℝ)^g₁*(N:ℝ)^a*(N:ℝ)^b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg1 (by positivity)) (by positivity)
      _ = (N:ℝ)^(-δ) := by
        rw [← Real.rpow_add hx,← Real.rpow_add hx]
        congr 1
        dsimp [g₁,a,b]
        ring
  · rw [ht]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    dsimp [t]
    linarith
  · rw [ht]
    calc
      (Nat.ceil (Cstar*likelihoodScale δ N):ℝ) ≤ (Cstar+1)*(N:ℝ)^a := hceil
      _ ≤ (N:ℝ)^g₂*(N:ℝ)^a := mul_le_mul_of_nonneg_right hg2 (by positivity)
      _ = (N:ℝ)^t := by
        rw [← Real.rpow_add hx]
        congr 1
        dsimp [g₂,a,t]
        ring
  · exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

end RepulsiveChaos
