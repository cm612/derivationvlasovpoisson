module
public import RepulsiveChaos.Restart.Variations
public import RepulsiveChaos.Restart.Rest.Step.AnalyticShell
public import RepulsiveChaos.Restart.Pure.Good

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Shape of the variation test after extracting the row cap (which is
independent of the eventual further restriction). -/
structure VariationList {N : ℕ} (δ σ : ℝ) (f : ℝ→Phase→ℝ)
    (φ : ℝ→ℝ→Phase→Phase) (a b : ℝ) (back late : Bool) (sh : RestartShell)
    (B C : ℝ) (K : ℕ) (ball C₁ Cdel γ : ℝ) (Kdel : ℕ)
    (Z : Config N) (S₀ : Finset (Fin N)) : Prop where
  loss : ((N-S₀.card:ℕ):ℝ)≤C*logScale N^K*likelihoodScale δ N
  row_cap : ∀ i∈S₀,(∑ j∈S₀.filter (fun j=>j≠i),
    shellU δ N sh.r*shellVisit δ N late sh.r ball φ b (Z i) (Z j)/shellEll δ N late sh.r)≤
      C*logScale N^K*(coreM δ N*avgTau δ N+(avgTau δ N)^2)
  tests : ∀ S⊆S₀,((S₀.card-S.card:ℕ):ℝ)≤Cdel*logScale N^Kdel*likelihoodScale δ N →
    let c := coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ
    ((back=false)→|offdiagSum S (fun i j=>shellGradient δ N late sh f φ b (Z i) (Z j) (c i).1)|≤
          likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ)) ∧
    offdiagSum S (fun i j=>shellTaylorCost δ N late sh ball φ b (Z i) (Z j) (C₁*‖c i‖/shellEll δ N late sh.r))≤
          likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ)

theorem shell_variation_list_family (δ σ T pad Cdata cdata a₀ Csh ball C₁ : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2)
    (ha : 0<a₀) (hCsh : 0<Csh) (hball : 0<ball) (hC₁ : 0<C₁) :
    ∃ B C : ℝ,0<B ∧ 0<C ∧ ∃ K : ℕ, ∀ (Cdel : ℝ) (Kdel : ℕ),0<Cdel →
    ∃ γ : ℝ,0<γ ∧ ∃ N₀ : ℕ,∀ f : ℝ→Phase→ℝ,RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ→ℝ→Phase→Phase,TransportsReference T pad f φ →
    ∀ N≥N₀,2≤N → ∀ a b : ℝ,a∈Icc 0 T → b∈Icc a T → b-a≤stepLength tuning N →
    ∀ back late : Bool,∀ sh : RestartShell,sh.Valid δ σ N Csh →
      ∃ G : Set (Config N),SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z∈G,∃ S₀,VariationList δ σ f φ a b back late sh B C K ball C₁ Cdel γ Kdel Z S₀ := by
  obtain ⟨B,C,hB,hC,K,h⟩ := shell_variation_test δ σ T pad Cdata cdata a₀ Csh ball C₁ tuning ht hδ hδ' hσ hσ' ha hCsh hball hC₁
  refine ⟨B,C,hB,hC,K,?_⟩
  intro Cdel Kdel hCd
  obtain ⟨γ,hγ,N₀,h⟩ := h Cdel Kdel hCd
  refine ⟨γ,hγ,N₀,?_⟩
  intro f hf φ hφ N hN hN2 a b ha' hb hlen back late sh hsh
  obtain ⟨G,hG,hZ⟩ := h f hf φ hφ N hN hN2 a b ha' hb hlen back late sh hsh
  refine ⟨G,hG,?_⟩
  intro Z hZG
  obtain ⟨S₀,hS₀,hI,hTest⟩ := hZ Z hZG
  have hdel : ((S₀.card-S₀.card:ℕ):ℝ)≤Cdel*logScale N^Kdel*likelihoodScale δ N := by
    have hL : 0≤logScale N := by linarith [StepRest.step_logScale_one_le hN2]
    simp only [Nat.sub_self,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hCd.le (pow_nonneg hL _)) (by unfold likelihoodScale;positivity)
  have ht₀ := hTest S₀ (Finset.Subset.refl _) hdel
  refine ⟨S₀,hS₀,ht₀.2.2,?_⟩
  intro S hS hdel
  have hh := hTest S hS hdel
  refine ⟨?_,by simpa [offdiagSum,ne_comm] using hh.2.1⟩
  intro hback
  have h := hh.1 hback
  simpa [offdiagSum,ne_comm] using h

/-- Analytic good-pair condition on a full configuration. -/
def TaylorPairs {N : ℕ} (δ : ℝ) (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase) (b : ℝ)
    (late : Bool) (sh : RestartShell) (B ball small : ℝ) (Z : Config N) : Prop :=
  let U := shellU δ N sh.r
  let ell := shellEll δ N late sh.r
  let P := shellPrimitive δ N late sh f φ b
  let I := shellVisit δ N late sh.r ball φ b
  let M := shellTaylorCost δ N late sh ball φ b
  let g := shellGradient δ N late sh f φ b
  ∀ i j : Fin N,j≠i →
    ‖g (Z i) (Z j)‖≤B*(U/ell)*I (Z i) (Z j) ∧
      ∀ e e' : Phase, (‖e‖+‖e'‖)/ell≤small →
        |P (Z i+stepUnscale N e) (Z j+stepUnscale N e')-P (Z i) (Z j)-
          g (Z i) (Z j) e-g (Z j) (Z i) e'|≤B*M (Z i) (Z j) ((‖e‖+‖e'‖)/ell)

/-- Intersect shell/lag events for a fixed step and orientation, also
removing the measurable null sets. The witnesses are selected only after
the event and are not used in its measurability. -/
theorem fixed_shell_events {N m : ℕ} (δ σ : ℝ) (f : ℝ→Phase→ℝ)
    (φ : ℝ→ℝ→Phase→Phase) (a b : ℝ) (sh : Fin m→RestartShell)
    (Bt B C ball small C₁ Cdel γ a₀ c₀ : ℝ) (K Kdel : ℕ)
    (hinter : ∀ (F : Fin m × Bool→Set (Config N)),
      (∀ k : Fin m × Bool,SampleGood δ a₀ 1 (productLaw f b N) (F k)) →
        SampleGood δ c₀ 1 (productLaw f b N) (⋂ k,F k))
    (hAna : ∀ k late,∃ Bad : Set (Config N),MeasurableSet Bad ∧ productLaw f b N Bad=0 ∧
      ∀ Z∉Bad,TaylorPairs δ f φ b late (sh k) Bt ball small Z)
    (hVar : ∀ back k late,∃ G : Set (Config N),SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z∈G,∃ S₀,VariationList δ σ f φ a b back late (sh k) B C K ball C₁ Cdel γ Kdel Z S₀) :
    ∃ E : Bool → Set (Config N), (∀ back,SampleGood δ c₀ 1 (productLaw f b N) (E back)) ∧
      ∀ back Z,Z∈E back → ∀ k late,TaylorPairs δ f φ b late (sh k) Bt ball small Z ∧
        ∃ S₀,VariationList δ σ f φ a b back late (sh k) B C K ball C₁ Cdel γ Kdel Z S₀ := by
  choose Bad hBm hBn hB using hAna
  choose G hG hGZ using hVar
  let F := fun back (k : Fin m × Bool) => G back k.1 k.2 ∩ (Bad k.1 k.2)ᶜ
  let E := fun back => ⋂ k,F back k
  have hF (back : Bool) (k : Fin m × Bool) : SampleGood δ a₀ 1 (productLaw f b N) (F back k) := by
    refine ⟨(hG back k.1 k.2).1.inter (hBm k.1 k.2).compl,?_⟩
    unfold F
    rw [compl_inter,compl_compl]
    refine (measure_union_le _ _).trans ?_
    rw [hBn k.1 k.2,add_zero]
    exact (hG back k.1 k.2).2
  refine ⟨E,fun back=>hinter (F back) (hF back),?_⟩
  intro back Z hZ k late
  have hmem : Z∈F back (k,late) := mem_iInter.mp hZ (k,late)
  exact ⟨hB k late Z hmem.2,hGZ back k late Z hmem.1⟩

end RepulsiveChaos.RestartRest
