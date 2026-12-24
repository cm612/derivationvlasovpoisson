module
public import RepulsiveChaos.Step.Rest.SquareBudget
public import RepulsiveChaos.Step.Rest.ReferenceContactCover

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- SC0 is already proved in stronger form in Likelihood/Stop.lean. -/
theorem max_speed_bound (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (B : ℝ) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z), ∀ i : Fin N,
          ‖(particleFlow δ σ t Z i).2‖ ≤ C*likelihoodScale δ N := by
  obtain ⟨C,c,hC,hc,N₀,h⟩ := preStop_path_caps δ σ T pad Cdata cdata B hδ hδ' hσ (by linarith) hB
  refine ⟨C,c,hC,hc,N₀,?_⟩
  intro f hf N hN hN2
  obtain ⟨G,hG,hsub,hcap⟩ := h f hf N hN hN2
  exact ⟨G,hG,hsub,fun Z hZ t ht i => (hcap Z hZ t ht i).1⟩

/-- Omitted labels: no price or component assumption is needed, only the
global pre-stop velocity bound and the uniform reference field. -/
theorem maxStepError_from_speed {N : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N)
    (hs : s.Valid T pad Cd cd) (M : ℝ) (hM : 0≤M) (i : Fin N)
    (hMax : ∀ t∈Icc s.a s.b,‖(physical s t i).2‖≤M*likelihoodScale s.δ N)
    (back : Bool) :
    maxStepError s back i≤(2*M+Cd)*likelihoodScale s.δ N := by
  let p := likelihoodScale s.δ N
  let D := spacingD N
  have hN := hs.1
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith [hs.2.2.1])
  have hp0 : 0≤p := by linarith
  have hD : 0<D := spacingD_pos (by omega)
  have hD1 : D≤1 := spacingD_le_one N (by omega)
  have hlen := step_length_le_spacing T pad Cd cd s hs
  have hf := hs.2.2.2.2.2.2.1
  have hl := launch_mem_step T pad Cd cd s hs back
  let C := (2*M+Cd)*p
  have hC : 0≤C := by unfold C;have := hf.C_pos;positivity
  have hvel (t : ℝ) (ht : t∈Icc s.a s.b) : ‖labelVelError s back i t‖≤C := by
    have h := reference_speed_cap T pad Cd cd s hs back i t ht
    unfold labelVelError C
    have h1 := hMax t ht
    have h2 := hMax _ hl
    have h3 := mul_le_mul_of_nonneg_left (hlen.trans hD1) hf.C_pos.le
    have h4 := mul_le_mul_of_nonneg_left hp hf.C_pos.le
    exact (norm_sub_le _ _).trans (by nlinarith)
  have hpos (t : ℝ) (ht : t∈Icc s.a s.b) : ‖labelPosError s back i t‖≤D*C := by
    have hder (v : ℝ) (hv : v∈Icc s.a s.b) := (step_label_deriv T pad Cd cd s hs back i v hv).1
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f:=labelPosError s back i) (C:=C)
      (fun v hv => (hder v hv).differentiableAt)
      (fun v hv => by rw [(hder v hv).deriv];exact hvel v hv)
      (convex_Icc s.a s.b) hl ht
    have hself : labelPosError s back i (stepLaunch s back)=0 := by unfold labelPosError;rw [refStep_self T pad Cd cd s hs back i,sub_self]
    rw [hself,sub_zero,Real.norm_eq_abs] at hmv
    have habs : |t-stepLaunch s back|≤D := (abs_le.mpr ⟨by linarith [hl.2,ht.1],by linarith [hl.1,ht.2]⟩).trans hlen
    exact hmv.trans ((mul_le_mul_of_nonneg_left habs hC).trans_eq (mul_comm _ _))
  obtain ⟨t,ht,he⟩ := (scaled_error_extrema T pad Cd cd s hs back i).1
  rw [← he]
  unfold scaledError
  dsimp only
  rw [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD)]
  exact max_le ((mul_le_mul_of_nonneg_left (hpos t ht) (inv_nonneg.mpr hD.le)).trans_eq (by field_simp;rfl)) (hvel t ht)

/-- SC2 deterministic once geometry and SC1/SC0 are supplied. The already
checked CP square estimate has no dependence on premise 2. -/
theorem total_error_bound_of_geometry (δ σ T pad Cdata cdata Cgeom M : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2)
    (hgeom : 0<Cgeom) (hM : 0≤M) (hCd : 0≤Cdata) :
    ∃ C : ℝ, 0<C ∧ ∃ K N₀ : ℕ,∀ N≥N₀,∀ s : PhysicalStep N, s.Valid T pad Cdata cdata →
      s.δ=δ → s.σ=σ → ∀ S : Finset (Fin N),GeometricStepOutput s S Cgeom Kgeom →
      (∀ t∈Icc s.a s.b,∀ i,‖(physical s t i).2‖≤M*likelihoodScale δ N) →
      (∫ t in Icc s.a s.b,∑ i,‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i‖^2)≤
        Cgeom*logScale N^Kgeom*N*(spacingD N)^3 →
      ∀ back,(∑ i,maxStepError s back i)≤C*logScale N^K/spacingD N := by
  obtain ⟨Cs,hCs,Ks,N₀,hSquare⟩ := scaled_error_square_budget δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  let C := 1+Cs+Cgeom*(2*M+Cdata)
  let K := max Ks Kgeom
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,hC,K,N₀,?_⟩
  intro N hN s hs hδs hσs S hS hspeed hExt back
  let D := spacingD N
  let L := logScale N
  let p := likelihoodScale δ N
  have hN2 := hs.1
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0<D := spacingD_pos (by omega)
  have hL : 1≤L := step_logScale_one_le hN2
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  have hD3 : (N:ℝ)*D^3=1 := by unfold D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hn.ne']
  have hp2 : p^2≤1/D := by
    unfold p likelihoodScale D spacingD
    rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)= -(1/3:ℝ) by ring,Real.rpow_neg hn.le]
    simp only [div_inv_eq_mul,one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by push_cast;linarith)
  let e := maxStepError s back
  have he0 (i : Fin N) : 0≤e i := by
    obtain ⟨t,ht,he⟩ := (scaled_error_extrema T pad Cdata cdata s hs back i).1
    change ‖scaledError s back t i‖=e i at he
    rw [← he];exact norm_nonneg _
  have hsq := hSquare N hN s hs hδs hσs S hS hExt back
  have hret : (∑ i∈S,e i)≤(1+Cs)*L^Ks/D := by
    have hc := sq_sum_le_card_mul_sum_sq (s:=S) (f:=e)
    have hSc : (S.card:ℝ)≤N := by exact_mod_cast S.card_le_univ.trans_eq (Fintype.card_fin N)
    have hb : (∑ i∈S,e i)^2≤(N:ℝ)*(Cs*L^Ks*D) := by
      exact hc.trans (mul_le_mul hSc hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn.le)
    have hND : (N:ℝ)*D=1/D^2 := by apply (eq_div_iff (by positivity)).mpr; nlinarith [hD3]
    have hB : (∑ i∈S,e i)^2≤((1+Cs)*L^Ks/D)^2 := by
      rw [show (N:ℝ)*(Cs*L^Ks*D)=Cs*L^Ks*((N:ℝ)*D) by ring,hND,mul_one_div] at hb
      refine hb.trans ?_
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hL1 : 1≤L^Ks := one_le_pow₀ hL
      have h1 := mul_le_mul_of_nonneg_right hL1 (show 0≤Cs*L^Ks by positivity)
      nlinarith [sq_nonneg Cs]
    exact le_of_sq_le_sq hB (by positivity)
  have hOmit (i : Fin N) : e i≤(2*M+Cdata)*p := by
    have hh := maxStepError_from_speed T pad Cdata cdata s hs M hM i (fun t ht => by rw [hδs];exact hspeed t ht i) back
    rw [hδs] at hh;exact hh
  let R := Finset.univ\S
  have hR : (R.card:ℝ)≤Cgeom*L^Kgeom*p := by
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    simpa [hδs] using hS.2.1
  have hsumR : (∑ i∈R,e i)≤Cgeom*(2*M+Cdata)*L^Kgeom/D := by
    refine (Finset.sum_le_sum fun i _ => hOmit i).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    calc
      _ ≤ (Cgeom*L^Kgeom*p)*((2*M+Cdata)*p) := mul_le_mul_of_nonneg_right hR (by positivity)
      _ = Cgeom*(2*M+Cdata)*L^Kgeom*p^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp2 (show 0≤Cgeom*(2*M+Cdata)*L^Kgeom by positivity)).trans_eq (by ring)
  have he : (∑ i,e i)=(∑ i∈S,e i)+∑ i∈R,e i := by
    have h := Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun i=>i∈S) (f:=e)
    rw [show (Finset.univ.filter (fun i=>i∈S))=S by ext i; simp,
      show (Finset.univ.filter (fun i=>i∉S))=R by ext i; simp [R]] at h
    exact h.symm
  rw [he]
  refine (add_le_add hret hsumR).trans ?_
  unfold C
  have hks : L^Ks≤L^K := pow_le_pow_right₀ hL (le_max_left _ _)
  have hkg : L^Kgeom≤L^K := pow_le_pow_right₀ hL (le_max_right _ _)
  calc
    _ ≤ (1+Cs)*L^K/D+Cgeom*(2*M+Cdata)*L^K/D := by gcongr
    _ = _ := by ring

end RepulsiveChaos.StepRest
