module
public import RepulsiveChaos.Stress.Rest.Increment

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Uniformity interfaces from the counting group. These are used only as
inputs to the reductions, and will be discharged by the exact W2 lemmas. -/
def RestCostBound (C : ℝ) : Prop :=
  ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ (P : CoordinateProj d) (H s rho : ℝ), speedScale p H → ∀ (c : FrameTests d), c.Valid →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j →
      excursionDirection a H i j e + excursionAffine a P H c i j e ≤ C

def RestCountBound : Prop :=
  ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ (H s rho : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ (i j : Fin n),
      {e : ℝ × ℝ | retainedExcursion a H s rho i j e}.Finite ∧
        (({e : ℝ × ℝ | retainedExcursion a H s rho i j e}.ncard : ℕ):ℝ) ≤ 4*(p.N:ℝ)^(2*p.D)

/-- A finite count and pointwise cost bound imply the quantitative pair
budget bound. -/
theorem pairLevel_le_of_count {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H s rho : ℝ) (c : FrameTests d) (i j : Fin n) {K C : ℝ}
    (hC : 0 ≤ C) (hfin : {e : ℝ × ℝ | retainedExcursion a H s rho i j e}.Finite)
    (hcard : (({e : ℝ × ℝ | retainedExcursion a H s rho i j e}.ncard : ℕ):ℝ) ≤ K)
    (hcost : ∀ e, excursionDirection a H i j e+excursionAffine a P H c i j e ≤ C) :
    pairLevel a P H s rho c i j ≤ ENNReal.ofReal (K*C) := by
  classical
  let S := hfin.toFinset
  have hmem (e : ℝ × ℝ) : e ∈ S ↔ retainedExcursion a H s rho i j e := hfin.mem_toFinset
  have hcard' : (S.card:ℝ) ≤ K := by
    dsimp [S]
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  unfold pairLevel
  rw [tsum_eq_sum (s:=S) (fun e he => by
    have hn : ¬retainedExcursion a H s rho i j e := fun hh => he ((hmem e).mpr hh)
    rw [if_neg hn])]
  calc
    _ ≤ ∑ _e ∈ S, ENNReal.ofReal C := Finset.sum_le_sum fun e he => by
      rw [if_pos ((hmem e).mp he)]
      exact ENNReal.ofReal_le_ofReal (hcost e)
    _ = ENNReal.ofReal ((S.card:ℝ)*C) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard' hC)

/-- Quantitative level bound, using only the two explicit counting inputs. -/
theorem levelBudget_uniform_of_count {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s rho C : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (P : CoordinateProj d) (c : FrameTests d) (hc : c.Valid) (hC : 0 ≤ C)
    (hcost : RestCostBound C) (hcount : RestCountBound) :
    levelBudget p a P H s rho c (fun _ _ _ => True) ≤
      ENNReal.ofReal (4*C*p.lam*(p.k:ℝ)^2*(p.N:ℝ)^(2*p.D)) := by
  classical
  let M := 4*(p.N:ℝ)^(2*p.D)*C
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpair (i j : Fin n) (hj : j ∈ Finset.Ioi i) : pairLevel a P H s rho c i j ≤ ENNReal.ofReal M := by
    obtain ⟨hfin,hcard⟩ := hcount p a ha H s rho hH hs hrho i j
    exact pairLevel_le_of_count a P H s rho c i j hC hfin hcard
      (fun e => hcost p a ha P H s rho hH c hc i j e (Finset.mem_Ioi.mp hj).ne)
  have hrow (i : Fin n) : (∑ j ∈ Finset.Ioi i, pairLevel a P H s rho c i j) ≤
      ENNReal.ofReal ((n:ℝ)*M) := by
    calc
      _ ≤ ∑ _j ∈ Finset.Ioi i, ENNReal.ofReal M := Finset.sum_le_sum fun j hj => hpair i j hj
      _ = ENNReal.ofReal (((Finset.Ioi i).card:ℝ)*M) := by
        rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Finset.Ioi i).card ≤ n by simpa using Finset.card_le_univ (Finset.Ioi i))) hM)
  have hsum : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, pairLevel a P H s rho c i j) ≤
      ENNReal.ofReal ((p.k:ℝ)^2*M) := by
    calc
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal ((n:ℝ)*M) := Finset.sum_le_sum fun i _ => hrow i
      _ = ENNReal.ofReal ((n:ℝ)*((n:ℝ)*M)) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
        simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [← mul_assoc,← pow_two]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha.count) 2) hM)
  have hlam := ha.valid.2.2.2.2.2.2.2.1.le
  have hH1 : 1 ≤ H := by obtain ⟨_,_,h,_⟩ := hH; exact h
  have hell : ell p H ≤ p.lam := by unfold ell; apply div_le_self hlam; nlinarith
  have heq : levelBudget p a P H s rho c (fun _ _ _ => True) =
      ENNReal.ofReal (ell p H) * ∑ i,∑ j ∈ Finset.Ioi i, pairLevel a P H s rho c i j := by
    simp only [levelBudget,and_true,pairLevel]
  rw [heq]
  calc
    _ ≤ ENNReal.ofReal p.lam * ENNReal.ofReal ((p.k:ℝ)^2*M) := by
      gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hlam]; congr 1; dsimp [M]; ring

/-- A9 reduction. The uniform level bound is independent of H and the frame
test; integration over a half-unit interval cannot enlarge it. -/
theorem excursionBudget_uniform_of_count {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {C : ℝ} (hC : 0 ≤ C) (hcost : RestCostBound C) (hcount : RestCountBound)
    {s : ℝ} (hs : s ∈ Icc 0 p.T) :
    excursionBudget p a s ≤ ENNReal.ofReal (4*C*p.lam*(p.k:ℝ)^2*(p.N:ℝ)^(2*p.D)) := by
  classical
  let B := ENNReal.ofReal (4*C*p.lam*(p.k:ℝ)^2*(p.N:ℝ)^(2*p.D))
  unfold excursionBudget
  refine sSup_le ?_
  rintro M ⟨d,hd,P,H,c,hH,hc,rfl⟩
  calc
    _ ≤ ∫⁻ _rho in Icc (1/2:ℝ) 1, B := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with rho hrho
      exact levelBudget_uniform_of_count p a ha hH hs hrho P c hc hC hcost hcount
    _ = B * ENNReal.ofReal (1-(1/2:ℝ)) := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
    _ ≤ _ := by
      apply mul_le_of_le_one_right (zero_le : 0 ≤ B) (by norm_num : ENNReal.ofReal (1-(1/2:ℝ)) ≤ 1)

end RepulsiveChaos.StressRest
