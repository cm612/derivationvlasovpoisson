module
public import ThermalChaos.Paths.Empirical.IID
public import ThermalChaos.Paths.Sharp.DoubleIntegral
public import ThermalChaos.Paths.Compare.Probability

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem empirical_lift_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T L : ℝ)
    (hβ : 0<β) (hCρ : 0<Cρ) (hT : 0<T) (hL : 0≤L) (ρ : Position g→ℝ) (heq : Equilibrium g s β Cρ ρ)
    (N : ℕ) (Z : Config g N) (hs : survives g s T Z) (Φ : (ℝ→LiftPhase)→ℝ) (hΦ : PathBL T L Φ) :
    |q N*∑ i,Φ (livePath g s Z i)-q N*∑ i,Φ (refPath g s ρ (Z i))|≤
      L*(T+1)*pathError g s ρ T Z := by
  let F := fun i : Fin N=>∫ t in Icc 0 T,‖particleAcceleration g s (liveLift g s t Z) i-
    E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖
  have hF0 (i : Fin N) : 0≤F i := integral_nonneg fun t=>norm_nonneg _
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
  have hpt (i : Fin N) : |Φ (livePath g s Z i)-Φ (refPath g s ρ (Z i))|≤L*(T+1)*F i := by
    have hD : pathDist T (livePath g s Z i) (refPath g s ρ (Z i))≤ENNReal.ofReal ((T+1)*F i) := by
      unfold pathDist
      apply iSup_le
      intro t
      apply iSup_le
      intro ht
      apply ENNReal.ofReal_le_ofReal
      have hh := live_ref_double_bound g hg s β Cρ hβ hCρ ρ heq N T hT Z hs i t ht
      change ‖(liveLift g s t Z i).2-(referenceLift g s ρ t (lift g (Z i))).2‖≤F i ∧
        ‖(liveLift g s t Z i).1-(referenceLift g s ρ t (lift g (Z i))).1‖≤t*F i at hh
      change ‖(liveLift g s t Z i).1-(referenceLift g s ρ t (lift g (Z i))).1‖+
        ‖(liveLift g s t Z i).2-(referenceLift g s ρ t (lift g (Z i))).2‖≤_
      nlinarith [hh.1,hh.2,mul_le_mul_of_nonneg_right ht.2 (hF0 i)]
    have hh := (hΦ.2 _ _).trans (show ENNReal.ofReal L*pathDist T (livePath g s Z i) (refPath g s ρ (Z i))≤ENNReal.ofReal L*ENNReal.ofReal ((T+1)*F i) from by gcongr)
    rw [←ENNReal.ofReal_mul hL] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa only [mul_assoc] using hh)
  rw [←mul_sub,abs_mul,abs_of_nonneg hq,←Finset.sum_sub_distrib]
  calc
    _≤q N*(∑ i : Fin N,|Φ (livePath g s Z i)-Φ (refPath g s ρ (Z i))|) := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hq
    _≤q N*(∑ i : Fin N,L*(T+1)*F i) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hpt i) hq
    _=L*(T+1)*(q N*∑ i : Fin N,F i) := by rw [←Finset.mul_sum];ring
    _≤_ := mul_le_mul_of_nonneg_left hpath (by positivity)

theorem eventual_pow_small (C α ε : ℝ) (hC : 0<C) (hα : 0<α) (hε : 0<ε) :
    ∃ N₀ : ℕ,∀ N : ℕ,N₀≤N→2≤N→C*(N:ℝ)^(-α)≤ε := by
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge ((C/ε)^(1/α:ℝ))
  refine ⟨N₀,?_⟩
  intro N hN hN2
  have hn : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0≤C/ε) _) (hN₀.trans (show (N₀:ℝ)≤(N:ℝ) by exact_mod_cast hN)) hα.le
  rw [←Real.rpow_mul (by positivity : 0≤C/ε),show (1/α)*α=1 by field_simp,Real.rpow_one] at hh
  rw [Real.rpow_neg hn.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mpr
  exact (div_le_iff₀ hε).mp hh |>.trans_eq (mul_comm _ _)

theorem empirical_paths_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T L : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε)
    (hpaths : ∃ C α : ℝ, 0<C ∧ 0<α ∧ ∃ N₀ : ℕ,∀ ρ,Equilibrium g s β Cρ ρ→
      ∀ N : ℕ,N₀≤N→2≤N→initialLaw g β ρ N {Z|pathBad g s ρ T C Z}≤ENNReal.ofReal (C*(N:ℝ)^(-α))) :
    ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
      ∀ Φ : (ℝ → LiftPhase) → ℝ, PathBL T L Φ →
        AEStronglyMeasurable (fun z : Phase g => Φ (refPath g s ρ z)) (phaseLaw g β ρ) →
        initialLaw g β ρ N
          {Z | ε < |(q N * ∑ i, Φ (livePath g s Z i)) -
            ∫ z, Φ (refPath g s ρ z) ∂phaseLaw g β ρ|} ≤ ENNReal.ofReal ε := by
  obtain ⟨C,α,hC,hα,NC,hc⟩ := hpaths
  obtain ⟨NP,hNP⟩ := eventual_pow_small C α (ε/2) hC hα (by positivity)
  obtain ⟨NE,hNE⟩ := eventual_pow_small (1+L*(T+1)*C) (1/3) (ε/2) (by positivity) (by norm_num) (by positivity)
  obtain ⟨NI,hNI⟩ := eventual_pow_small (4/ε^2) 1 (ε/2) (by positivity) (by norm_num) (by positivity)
  refine ⟨max NC (max NP (max NE NI)),?_⟩
  intro ρ hρ N hN0 hN Φ hΦ hm
  have hNC : NC≤N := (le_max_left _ _).trans hN0
  have hNP' : NP≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hNE' : NE≤N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hNI' : NI≤N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  letI := FlowProofs.fe_phase_probability g hg s β Cρ hβ hCρ ρ hρ
  let μ := initialLaw g β ρ N
  let G := {Z : Config g N|pathBad g s ρ T C Z}
  let E := {Z : Config g N|ε/2 < |q N*∑ i,Φ (refPath g s ρ (Z i))-(∫ z,Φ (refPath g s ρ z) ∂phaseLaw g β ρ)|}
  have hP : μ G≤ENNReal.ofReal (ε/2) := (hc ρ hρ N hNC hN).trans (ENNReal.ofReal_le_ofReal (hNP N hNP' hN))
  have hI : μ E≤ENNReal.ofReal (ε/2) := by
    have hh := ep_chebyshev g s β ρ Φ hΦ.1 hm N (by omega) ε hε
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hh' := hNI N hNI' hN
    rw [Real.rpow_neg_one] at hh'
    have he : (4/ε^2)*(N:ℝ)⁻¹=4/(ε^2*N) := by field_simp
    rwa [he] at hh'
  have hsub : {Z : Config g N|ε < |q N*∑ i,Φ (livePath g s Z i)-(∫ z,Φ (refPath g s ρ z) ∂phaseLaw g β ρ)|}⊆G∪E := by
    intro Z hz
    by_contra hn
    have hG : Z∉G := fun h=>hn (Or.inl h)
    have hE : Z∉E := fun h=>hn (Or.inr h)
    have hs : survives g s T Z := by by_contra hh;exact hG (Or.inl hh)
    have hp : pathError g s ρ T Z≤C*(N:ℝ)^(-(1/3:ℝ)) := by
      change ¬ pathBad g s ρ T C Z at hG
      unfold pathBad at hG
      push_neg at hG
      have he : (-1:ℝ)/3=-(1/3:ℝ) := by ring
      simpa only [he] using hG.2
    have hdiff := empirical_lift_bound g hg s β Cρ T L hβ hCρ hT hL ρ hρ N Z hs Φ hΦ
    have hd : |q N*∑ i,Φ (livePath g s Z i)-q N*∑ i,Φ (refPath g s ρ (Z i))|≤ε/2 := by
      apply hdiff.trans
      apply (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      have hh := hNE N hNE' hN
      nlinarith [Real.rpow_nonneg (by positivity : 0≤(N:ℝ)) (-(1/3:ℝ))]
    have hE' : |q N*∑ i,Φ (refPath g s ρ (Z i))-(∫ z,Φ (refPath g s ρ z) ∂phaseLaw g β ρ)|≤ε/2 := le_of_not_gt hE
    have hsum := abs_sub_le (q N*∑ i,Φ (livePath g s Z i)) (q N*∑ i,Φ (refPath g s ρ (Z i))) (∫ z,Φ (refPath g s ρ z) ∂phaseLaw g β ρ)
    exact not_lt_of_ge (hsum.trans (by linarith)) hz
  calc
    _≤μ (G∪E) := measure_mono hsub
    _≤μ G+μ E := measure_union_le _ _
    _≤ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) := add_le_add hP hI
    _=_ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring

def EncounterBounds (g : Geometry) (s : Sign) (β Cρ T : ℝ) : Prop :=
  ∃ C α : ℝ,0<C ∧ 0<α ∧ ∀ ρ,Equilibrium g s β Cρ ρ→∀ N : ℕ,2≤N→
    (∀ δ : ℝ,0<δ→δ≤1→initialLaw g β ρ N {Z|closeBad g s T (δ/N) Z}≤
      ENNReal.ofReal (C*(δ+(N:ℝ)⁻¹)^α)) ∧
    ∀ (i : Fin N) (b : ℝ),0<b→initialLaw g β ρ N {Z|taggedBad g s i T b Z}≤
      ENNReal.ofReal (C*((N:ℝ)*b^2+(N:ℝ)^(-α)))

theorem no_close_encounters_of (g : Geometry) (s : Sign) (β Cρ T ε : ℝ) (hε : 0<ε)
    (hb : EncounterBounds g s β Cρ T) :
    ∃ δ₀ η : ℝ, 0 < δ₀ ∧ 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z} ≤
          ENNReal.ofReal ε) ∧
        (∀ (i : Fin N) (b : ℝ), 0 < b → b ≤ η * (N:ℝ)^(-(1/2 : ℝ)) →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤ ENNReal.ofReal ε) := by
  obtain ⟨C,α,hC,hα,h⟩ := hb
  let δ₀ := min 1 ((ε/C)^(1/α:ℝ)/2)
  let η := Real.sqrt (ε/(2*C))
  have hδ₀ : 0<δ₀ := lt_min (by norm_num) (by positivity)
  have hη : 0<η := by unfold η;positivity
  obtain ⟨Nδ,hNδ⟩ := eventual_pow_small 1 1 δ₀ (by norm_num) (by norm_num) hδ₀
  obtain ⟨Nα,hNα⟩ := eventual_pow_small C α (ε/2) hC hα (by positivity)
  refine ⟨δ₀,η,hδ₀,hη,max Nδ Nα,?_⟩
  intro ρ hρ N hN0 hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hq := hNδ N ((le_max_left _ _).trans hN0) hN
  rw [Real.rpow_neg_one,one_mul] at hq
  obtain ⟨hclose,htag⟩ := h ρ hρ N hN
  constructor
  · intro δ hδ hδb
    refine (hclose δ hδ (hδb.trans (min_le_left _ _))).trans (ENNReal.ofReal_le_ofReal ?_)
    have hh : δ+(N:ℝ)⁻¹≤(ε/C)^(1/α:ℝ) := by
      have he := min_le_right (1:ℝ) ((ε/C)^(1/α:ℝ)/2)
      linarith
    have hh' := Real.rpow_le_rpow (by positivity : 0≤δ+(N:ℝ)⁻¹) hh hα.le
    rw [←Real.rpow_mul (by positivity : 0≤ε/C),show (1/α)*α=1 by field_simp,Real.rpow_one] at hh'
    exact (mul_le_mul_of_nonneg_left hh' hC.le).trans_eq (by field_simp)
  · intro i b hb0 hbb
    refine (htag i b hb0).trans (ENNReal.ofReal_le_ofReal ?_)
    have hA : C*(N:ℝ)^(-α)≤ε/2 := hNα N ((le_max_right _ _).trans hN0) hN
    have hs : b^2≤η^2*(N:ℝ)^(-1:ℝ) := by
      have hh := pow_le_pow_left₀ hb0.le hbb 2
      have he : ((N:ℝ)^(-(1/2:ℝ)))^2=(N:ℝ)^(-1:ℝ) := by
        rw [←Real.rpow_natCast ((N:ℝ)^(-(1/2:ℝ))) 2,←Real.rpow_mul hn.le]
        norm_num
      rwa [mul_pow,he] at hh
    have hB : C*((N:ℝ)*b^2)≤ε/2 := by
      have h := mul_le_mul_of_nonneg_left hs hn.le
      rw [Real.rpow_neg_one,mul_left_comm,mul_inv_cancel₀ hn.ne',mul_one] at h
      have he : η^2=ε/(2*C) := Real.sq_sqrt (by positivity)
      rw [he] at h
      have hh := mul_le_mul_of_nonneg_left h hC.le
      have hC' : C*(ε/(2*C))=ε/2 := by field_simp
      rwa [hC'] at hh
    linarith

end ThermalChaos.PathsProofs
