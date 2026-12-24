module
public import ThermalChaos.Paths.Sharp.SingleHit
public import ThermalChaos.Paths.Sharp.Probability

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem few_hit_complement {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) (S : Set α) (hS : MeasurableSet S)
    (h : (n:ℝ≥0∞)*μ S≤1/2) :
    (1/2:ℝ≥0∞)≤(μ Sᶜ)^n := by
  let ν := Measure.pi (fun _ : Fin n=>μ)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>μ)))
  let A := fun i : Fin n=>{X : Fin n→α|X i∈S}
  have hA (i) : MeasurableSet (A i) := measurable_pi_apply i hS
  let B := ⋃ i,A i
  have hBm : MeasurableSet B := MeasurableSet.iUnion hA
  have hB : ν B≤1/2 := by
    calc
      _≤∑ i : Fin n,ν (A i) := by simpa only [B,tsum_fintype] using measure_iUnion_le (μ:=ν) A
      _=∑ _i : Fin n,μ S := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (MeasurePreserving.measure_preimage (measurePreserving_eval (fun _ : Fin n=>μ) i) hS.nullMeasurableSet)
      _=_ := by simp [Finset.sum_const,nsmul_eq_mul]
      _≤_ := h
  have he : Bᶜ=Set.pi univ (fun _ : Fin n=>Sᶜ) := by ext X;simp [B,A]
  have hh : ν Bᶜ=(μ Sᶜ)^n := by rw [he,Measure.pi_pi];simp [Finset.prod_const]
  rw [←hh,measure_compl hBm (measure_ne_top _ _),measure_univ]
  exact (by norm_num : (1/2:ℝ≥0∞)=1-1/2).le.trans (tsub_le_tsub_left hB _)

/-- Uniform local cone data.  The union may be made small by taking two balls
of sufficiently small fixed relative radius instead of full angular cones.
This interface is to be proved from the Gibbs density lower bound and
the Coulomb singularity, never a hypothesis of the frozen theorem. -/
def SharpConeData (g : Geometry) (s : Sign) (β Cρ : ℝ) : Prop :=
  ∃ c d p : ℝ,0<c ∧ 0<d ∧ 0<p ∧ ∃ N₀ : ℕ,
    ∀ ρ : Position g→ℝ,Equilibrium g s β Cρ ρ→∀ N : ℕ,N₀≤N→2≤N→
      ∃ S : Set (Position g),MeasurableSet S ∧ ENNReal.ofReal c≤mu g ρ S ∧
        ∀ x∈S,∃ U V : Set (Position g),MeasurableSet U ∧ MeasurableSet V ∧
          ENNReal.ofReal (p*q N)≤mu g ρ U ∧ ENNReal.ofReal (p*q N)≤mu g ρ V ∧
          mu g ρ (U∪V)≤ENNReal.ofReal (q N/2) ∧
          ∀ y∈U,∀ z∈V,d*(N:ℝ)^(-(1/3:ℝ))≤
            ‖q N • forceKernel g (q N) x y-q N • forceKernel g (q N) x z‖

theorem force_mean_lower_of_cones (g : Geometry) (s : Sign) (β Cρ : ℝ)
    (hCρ : 0<Cρ) (hcone : SharpConeData g s β Cρ) : ForceMeanLower g s β Cρ := by
  obtain ⟨c,d,p,hc,hd,hp,N₀,h⟩ := hcone
  refine ⟨c*d*p/8,by positivity,N₀,?_⟩
  intro ρ hρ N hN0 hN
  obtain ⟨S,hS,hSm,hdata⟩ := h ρ hρ N hN0 hN
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ.density
  cases N with
  | zero => omega
  | succ n =>
    let b := ((n+1:ℕ):ℝ)^(-(1/3:ℝ))
    have hb : 0<b := by unfold b;positivity
    let Q := q (n+1)
    have hQ : 0<Q := by unfold Q q;positivity
    have hNq : Q*((n+1:ℕ):ℝ)=1 := by unfold Q q;field_simp
    have hq : Q*(n:ℝ)≤1 := by push_cast at hNq;linarith
    have hqhalf : 1/2≤Q*(n:ℝ) := by
      have hn : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
      push_cast at hNq
      nlinarith [mul_le_mul_of_nonneg_left hn hQ.le]
    let F := forceKernel g Q
    let ν := Measure.pi (fun _ : Fin (n+1)=>mu g ρ)
    let φ := fun x : Position g=>fun v : Pos=>ENNReal.ofReal ‖Q • v-gradient (potential g ρ) x.val‖
    have hFm := forceKernel_meas g Q
    have hφ : Measurable (Function.uncurry φ) := by
      have hG : Measurable (fun x : Position g=>gradient (potential g ρ) x.val) := (FlowProofs.fe_gradient_meas (potential g ρ)).comp measurable_subtype_coe
      have h1 : Measurable (fun z : Position g×Pos=>Q • z.2) :=
        (measurable_const : Measurable (fun _ : Position g×Pos=>Q)).smul measurable_snd
      have h2 : Measurable (fun z : Position g×Pos=>gradient (potential g ρ) z.1.val) := hG.comp measurable_fst
      exact (h1.sub h2).norm.ennreal_ofReal
    have hrow (i : Fin (n+1)) :
        ENNReal.ofReal (c*d*p/8*b)≤∫⁻ X,φ (X i) (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) ∂ν := by
      rw [row_condition (mu g ρ) n i F hFm φ hφ]
      have hrowS (x : Position g) (hx : x∈S) :
          ENNReal.ofReal (d*p/8*b)≤∫⁻ Y,φ x (∑ j : Fin n,F x (Y j)) ∂Measure.pi (fun _=>mu g ρ) := by
        obtain ⟨U,V,hU,hV,hμU,hμV,hμ,hsep⟩ := hdata x hx
        let f := fun y=>Q • F x y
        let u := -gradient (potential g ρ) x.val
        have hf : Measurable f := (measurable_const : Measurable (fun _ : Position g=>Q)).smul (forceKernel_row_meas g Q x)
        have hh := iid_single_hit_lower (mu g ρ) n f hf u U V hU hV (d*b) (by positivity)
          (ENNReal.ofReal (p*Q)) hμU hμV hsep
        have hS' : (1/2:ℝ≥0∞)≤(mu g ρ (U∪V)ᶜ)^(n-1) := by
          apply few_hit_complement (mu g ρ) _ _ (hU.union hV)
          calc
            _≤((n-1:ℕ):ℝ≥0∞)*ENNReal.ofReal (Q/2) := by gcongr
            _≤(n:ℝ≥0∞)*ENNReal.ofReal (Q/2) := by gcongr;omega
            _≤_ := by
              rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_one,←ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
              exact ENNReal.ofReal_le_ofReal (by nlinarith)
        have hlow : ENNReal.ofReal (d*p/8*b)≤(n:ℝ≥0∞)*(ENNReal.ofReal (d*b/2)*ENNReal.ofReal (p*Q))*(1/2:ℝ≥0∞) := by
          rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat],←ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hqhalf (by positivity : 0≤d*p*b)])
        have hstep : (n:ℝ≥0∞)*(ENNReal.ofReal (d*b/2)*ENNReal.ofReal (p*Q))*(1/2:ℝ≥0∞)≤
          (n:ℝ≥0∞)*(ENNReal.ofReal (d*b/2)*ENNReal.ofReal (p*Q))*(mu g ρ (U∪V)ᶜ)^(n-1) := by gcongr
        refine (hlow.trans hstep).trans ?_
        refine hh.trans_eq ?_
        apply lintegral_congr
        intro Y
        unfold φ f u
        congr 1
        congr 1
        rw [←Finset.smul_sum]
        abel
      calc
        _≤ENNReal.ofReal (d*p/8*b)*mu g ρ S := by
          -- use c times the conditional constant
          calc
            _=ENNReal.ofReal (d*p/8*b)*ENNReal.ofReal c := by rw [←ENNReal.ofReal_mul (by positivity)];congr 1;ring
            _≤_ := by gcongr
        _=∫⁻ x,S.indicator (fun _=>ENNReal.ofReal (d*p/8*b)) x ∂mu g ρ := by rw [lintegral_indicator_const hS]
        _≤_ := by
          apply lintegral_mono
          intro x
          by_cases hx : x∈S
          · rw [indicator_of_mem hx];exact hrowS x hx
          · rw [indicator_of_notMem hx];exact zero_le
    have hrm := row_meas (n+1) F hFm φ hφ
    change ENNReal.ofReal (c*d*p/8*b)≤∫⁻ X,ENNReal.ofReal (Q*∑ i : Fin (n+1),‖Q • (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j))-gradient (potential g ρ) (X i).val‖) ∂ν
    simp_rw [ENNReal.ofReal_mul hQ.le,ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    change _≤∫⁻ X,ENNReal.ofReal Q*∑ i : Fin (n+1),φ (X i) (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) ∂ν
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _=>hrm i),lintegral_finsetSum' _ (fun i _=>(hrm i).aemeasurable)]
    calc
      _=ENNReal.ofReal Q*∑ _i : Fin (n+1),ENNReal.ofReal (c*d*p/8*b) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [←mul_assoc,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hQ.le,hNq,ENNReal.ofReal_one,one_mul]
      _≤_ := by gcongr;exact hrow _

end ThermalChaos.PathsProofs
