module
public import ThermalChaos.Paths.Sharp.DoubleIntegral
public import ThermalChaos.Paths.Compare.Probability

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

def ForceMeanLower (g : Geometry) (s : Sign) (β Cρ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ENNReal.ofReal (c * (N:ℝ)^(-(1/3 : ℝ))) ≤
          ∫⁻ X, ENNReal.ofReal (Yforce g ρ (q N) X) ∂(Measure.pi fun _ : Fin N => mu g ρ)

theorem paths_sharp_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T)
    (hvel : PositionTransfer g s β Cρ a) (hL2 : ForceTransferL2 g s β Cρ a)
    (hmean : ForceMeanLower g s β Cρ) :
    ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        initialLaw g β ρ N
          {Z | survives g s T Z ∧ pathError g s ρ T Z < c * (N:ℝ)^(-(1/3 : ℝ))} ≤
            ENNReal.ofReal (C * (N:ℝ)^(-α)) := by
  obtain ⟨d,hd,Nd,hD⟩ := hmean
  obtain ⟨L,hL,hLip⟩ := E_periodic_lipschitz g hg s β Cρ hβ hCρ
  obtain ⟨c,hc,hLoss⟩ := hloss
  obtain ⟨C,hC,NC,hC'⟩ := hLoss T hT
  obtain ⟨κ₀,hκ₀,hclose⟩ := force_integral_close_of g hg s β Cρ a hβ hCρ hrow A hA T hT (d/2) (by positivity) hvel hL2
  let κ := min κ₀ (1/(2*C))
  have hκ : 0<κ := lt_min hκ₀ (by positivity)
  obtain ⟨B,α,hB,hα,NB,hb⟩ := hclose κ hκ (min_le_left _ _)
  obtain ⟨NM,hNM⟩ := transfer_Mstar_large κ hκ
  let α' := min (min (c*κ) (1/2)) α
  have hα' : 0<α' := lt_min (lt_min (by positivity) (by norm_num)) hα
  let D := 1+T^2*L/2
  have hD0 : 0<D := by unfold D;positivity
  let d' := T*d/(2*D)
  have hd' : 0<d' := by unfold d';positivity
  refine ⟨d',C*Real.exp c+C+B,α',hd',by positivity,hα',max Nd (max NM (max NC NB)),?_⟩
  intro ρ hρ N hN0 hN
  have hNd : Nd≤N := (le_max_left _ _).trans hN0
  have hNm : NM≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hNC : NC≤N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hNB : NB≤N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hM := hNM N hNm
  let M := Mstar κ N
  let G := commonLevel g s a ρ A T N M
  let m := ∫ X,Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N=>mu g ρ)
  let b := (N:ℝ)^(-(1/3:ℝ))
  let Bad := {Z : Config g N|¬(Z∈G→|(∫ t in Icc 0 T,Yforce g ρ 0 (configPos (liveFlow g s t Z)))-T*m|≤(d/2)*T*b)}
  let μ := initialLaw g β ρ N
  have hn : 1≤(N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  have hb0 : 0<b := by unfold b;positivity
  have hBad : μ Bad≤ENNReal.ofReal (B*(N:ℝ)^(-α)) := hb ρ hρ N hNB hN
  have hGc : μ Gᶜ≤ENNReal.ofReal ((C*Real.exp c+C)*(N:ℝ)^(-min (c*κ) (1/2))) := by
    have he : Gᶜ={Z : Config g N|stopTime g s a ρ M A Z≤ENNReal.ofReal T} := by ext Z;simp [G,commonLevel,not_lt]
    rw [he]
    exact (hC' ρ hρ N hNC hN M hM).trans (ENNReal.ofReal_le_ofReal (paths_loss_arith c C κ hc hC hκ (min_le_right _ _) N hN))
  have hm : d*b≤m := by
    letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ.density
    let πN := Measure.pi (fun _ : Fin N=>mu g ρ)
    letI : IsProbabilityMeasure πN := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>mu g ρ)))
    obtain ⟨hf,K,hK⟩ := yforce_bounded_measurable g hg Cρ hCρ ρ hρ.density N hN
    have hi := (bounded_memLp_two πN _ hf K hK).integrable (by norm_num)
    have hh := hD ρ hρ N hNd hN
    have hnn (X : Fin N→Position g) : 0≤Yforce g ρ (q N) X := by unfold Yforce q;positivity
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn)).mp hh
  have hsub : {Z : Config g N|survives g s T Z∧pathError g s ρ T Z<d'*b}⊆Gᶜ∪Bad := by
    intro Z hZ
    by_contra h
    have hG : Z∈G := by simpa only [mem_union,not_or,mem_compl_iff,not_not] using (show Z∉Gᶜ from fun h'=>h (Or.inl h'))
    have hBgood : Z∉Bad := fun h'=>h (Or.inr h')
    have htol : |(∫ t in Icc 0 T,Yforce g ρ 0 (configPos (liveFlow g s t Z)))-T*m|≤(d/2)*T*b := by
      have hh : Z∈G→_ := Classical.not_not.mp hBgood
      exact hh hG
    let F := fun i : Fin N=>∫ t in Icc 0 T,‖particleAcceleration g s (liveLift g s t Z) i-
      E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖
    have hq : 0≤q N := by unfold q;positivity
    have hpath : q N*(∑ i : Fin N,F i)≤pathError g s ρ T Z := by
      unfold pathError
      apply mul_le_mul_of_nonneg_left _ hq
      apply Finset.sum_le_sum
      intro i hi
      have hS : 0≤sSup {r | ∃ t∈Icc 0 T,r=phaseDistance g (liveFlow g s t Z i) (referenceFlow g s ρ t (Z i))} := by
        apply Real.sSup_nonneg
        rintro r ⟨t,ht,rfl⟩
        unfold phaseDistance
        exact add_nonneg ((GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.1 g _ _).1 (norm_nonneg _)
      exact le_add_of_nonneg_left hS
    have hdouble := force_double_integration_proof g hg s β Cρ hβ hCρ ρ hρ L (hLip ρ hρ).1 N hN T hT Z hZ.1
    have hlow : T*d*b/2≤∫ t in Icc 0 T,Yforce g ρ 0 (configPos (liveFlow g s t Z)) := by
      linarith [neg_le_abs ((∫ t in Icc 0 T,Yforce g ρ 0 (configPos (liveFlow g s t Z)))-T*m),
        mul_le_mul_of_nonneg_left hm hT.le]
    have hupper : (∫ t in Icc 0 T,Yforce g ρ 0 (configPos (liveFlow g s t Z)))≤D*pathError g s ρ T Z :=
      hdouble.trans (mul_le_mul_of_nonneg_left hpath hD0.le)
    have hbad : D*pathError g s ρ T Z<D*(d'*b) := mul_lt_mul_of_pos_left hZ.2 hD0
    have he : D*(d'*b)=T*d*b/2 := by unfold d';field_simp
    rw [he] at hbad
    linarith
  change μ _≤_
  calc
    _≤μ (Gᶜ∪Bad) := measure_mono hsub
    _≤μ Gᶜ+μ Bad := measure_union_le _ _
    _≤ENNReal.ofReal ((C*Real.exp c+C)*(N:ℝ)^(-min (c*κ) (1/2)))+ENNReal.ofReal (B*(N:ℝ)^(-α)) := add_le_add hGc hBad
    _≤ENNReal.ofReal ((C*Real.exp c+C)*(N:ℝ)^(-α'))+ENNReal.ofReal (B*(N:ℝ)^(-α')) := by
      apply add_le_add <;> apply ENNReal.ofReal_le_ofReal <;> gcongr
      · exact min_le_left _ _
      · exact min_le_right _ _
    _=_ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring

end ThermalChaos.PathsProofs
