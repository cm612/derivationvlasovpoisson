module
public import ThermalChaos.Chaos.Defs
public import ThermalChaos.Stop.Time.Basic
public import ThermalChaos.Partition.Kernel.Decomposition

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos ThermalChaos.StopProofs MeasureTheory Set
open scoped ENNReal

theorem lt_likelihood_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A T : ℝ, 0 ≤ A → 0 ≤ T → ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ m : ℕ, 1 ≤ m → ∀ Z : Config g N,
        ENNReal.ofReal T < stopTime g s a ρ (m : ℝ) A Z → ∀ t ∈ Icc 0 T,
          likelihoodFactor g s β ρ Z t ≤
            Real.exp (C * (1 + Real.exp (A * T)) * m + s.val * β * (Dval g a ρ (configPos (liveFlow g s t Z)) +
              Jval g (configPos (liveFlow g s t Z)))) := by
  obtain ⟨C₀,hC₀,hD⟩ := PartitionProofs.split_decomposition_proof g hg Cρ hCρ
  let C := β*(3+C₀)
  have hC : 0<C := by positivity
  refine ⟨C,hC,fun A T hA hT a ha ha' ρ heq N hN m hm Z hτ t ht=>?_⟩
  have hτt : ENNReal.ofReal t < stopTime g s a ρ (m:ℝ) A Z :=
    (ENNReal.ofReal_le_ofReal ht.2).trans_lt hτ
  have hs := (FlowProofs.fb_survives_iff g s Z t ht.1).mpr
    (hτt.trans_le (stop_le_lifetime g hg s a ρ (m:ℝ) A N hN Z))
  have hbad : ¬StopEvent g s a ρ (m:ℝ) A t (liveFlow g s t Z) :=
    fun hb=>not_lt_of_ge (stop_le_of_event g s a ρ (m:ℝ) A Z t ht.1 hs hb) hτt
  have hi : InitGood g a ρ (m:ℝ) Z := by
    by_contra hn
    unfold stopTime at hτ
    rw [if_neg hn] at hτ
    exact not_lt_zero hτ
  have hq : 0<q N := by unfold q;positivity
  have hdist : PosDistinct g (configPos (liveFlow g s t Z)) := by
    intro i j hij
    have h : (q N)^2 < pairDist g (configPos (liveFlow g s t Z)) i j :=
      lt_of_not_ge (fun hc=>hbad (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,j,hij,hc⟩)))))
    exact (by positivity : (0:ℝ)<(q N)^2).trans h
  obtain ⟨hDecomp,hJ⟩ := hD a ha ha' ρ heq.density N hN _ hdist
  have hL : |Lval g a ρ (configPos (liveFlow g s t Z))| < Kfun m A t :=
    lt_of_not_ge (fun h=>hbad (Or.inl h))
  have hB := hi.1
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hK : Kfun m A t ≤ 2*m*Real.exp (A*T) := by
    unfold Kfun
    gcongr
    exact ht.2
  have hcoeff : β*((m:ℝ)+2*m*Real.exp (A*T)+C₀) ≤ C*(1+Real.exp (A*T))*m := by
    dsimp [C]
    have hExp : 0≤Real.exp (A*T) := (Real.exp_pos _).le
    have hC1 : C₀≤C₀*m := by nlinarith
    have hC2 : 0≤C₀*Real.exp (A*T)*m := by positivity
    have hC3 : 0≤(m:ℝ)*Real.exp (A*T) := by positivity
    have hcoef : (m:ℝ)+2*m*Real.exp (A*T)+C₀ ≤ (3+C₀)*(1+Real.exp (A*T))*m := by nlinarith
    calc _ ≤ β*((3+C₀)*(1+Real.exp (A*T))*m) := mul_le_mul_of_nonneg_left hcoef hβ.le
         _ = _ := by ring
  have hraw : s.val*(B g ρ (configPos (liveFlow g s t Z))-B g ρ (configPos Z)-
      (Dval g a ρ (configPos (liveFlow g s t Z))+Jval g (configPos (liveFlow g s t Z)))) ≤
        (m:ℝ)+2*m*Real.exp (A*T)+C₀ := by
    rw [abs_le] at hDecomp hB
    rw [abs_lt] at hL
    cases s <;> simp only [Sign.val] <;> linarith
  unfold likelihoodFactor
  apply Real.exp_le_exp.mpr
  change s.val*β*(B g ρ (configPos (liveFlow g s t Z))-B g ρ (configPos Z)) ≤ _
  have hr := mul_le_mul_of_nonneg_left hraw hβ.le
  nlinarith [hcoeff]

theorem likelihood_bound_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (A T : ℝ) (hA : 0 ≤ A) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ m : ℕ, 1 ≤ m → ∀ Z : Config g N,
        ENNReal.ofReal T < stopTime g s a ρ (m : ℝ) A Z → ∀ t ∈ Icc 0 T,
          likelihoodFactor g s β ρ Z t ≤
            Real.exp (C * m + s.val * β * (Dval g a ρ (configPos (liveFlow g s t Z)) +
              Jval g (configPos (liveFlow g s t Z))))  := by
  obtain ⟨C,hC,h⟩ := lt_likelihood_bound g hg s β Cρ hβ hCρ
  refine ⟨C*(1+Real.exp (A*T)),by positivity,fun a ha ha' ρ heq N hN m hm Z hZ t ht=>?_⟩
  exact h A T hA hT.le a ha ha' ρ heq N hN m hm Z hZ t ht

end ThermalChaos.ChaosProofs
