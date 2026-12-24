module
public import ThermalChaos.Infra.Flow.Descent

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem flow_volume_of (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hDm : MeasurableSet (survivalDomain g s N t))
    (hF : Measurable (liveFlow g s t : Config g N→Config g N))
    (hcell : MeasurableSet cell) (hproj : Measurable (project g))
    (hlift : ∀ (A : Set (LiftConfig N)), MeasurableSet A → (∀ Z ∈ A, liftSurvives g s t Z) →
      MeasurableSet (liftFlow g s t '' A) ∧ volume (liftFlow g s t '' A) = volume A) :
    MeasurableSet (survivalImage g s N t) ∧
    InjOn (liveFlow g s t) (survivalDomain g s N t) ∧
    Measurable (inverseLive g s N t) ∧
    (∀ Z ∈ survivalDomain g s N t, inverseLive g s N t (liveFlow g s t Z)=Z) ∧
    (∀ Y ∈ survivalImage g s N t, liveFlow g s t (inverseLive g s N t Y)=Y) ∧
    MeasurePreserving (liveFlow g s t)
      ((configMeasure g N).restrict (survivalDomain g s N t))
      ((configMeasure g N).restrict (survivalImage g s N t)) := by
  classical
  let D := survivalDomain g s N t
  let I := survivalImage g s N t
  let F : Config g N → Config g N := liveFlow g s t
  let G := inverseLive g s N t
  let μ := configMeasure g N
  have hinj : InjOn F D := fd_injOn g hg s N t ht
  have hcomp (Z : Config g N) : projectConfig g (liftFlow g s t (liftConfig g Z))=F Z := by
    change projectConfig g (liftFlow g s t (liftConfig g Z))=projectConfig g (liveLift g s t Z)
    rw [liveLift_eq_liftFlow]
  have hImg (B : Set (Config g N)) (hBm : MeasurableSet B) (hBD : B ⊆ D) :
      MeasurableSet (F '' B) ∧ μ (F '' B)=μ B := by
    obtain ⟨hA,hAeq⟩ := fd_lift_image_measure g N hcell hproj B hBm
    obtain ⟨hA',hA'eq⟩ := hlift (liftConfig g '' B) hA (by rintro _ ⟨Z,hZ,rfl⟩; exact hBD hZ)
    have hp : InjOn (projectConfig g) (liftFlow g s t '' (liftConfig g '' B)) := by
      rintro _ ⟨_,⟨X,hX,rfl⟩,rfl⟩ _ ⟨_,⟨Y,hY,rfl⟩,rfl⟩ he
      rw [hcomp,hcomp] at he
      rw [hinj (hBD hX) (hBD hY) he]
    obtain ⟨hm,he⟩ := fd_descent_of g N _ hA' hp hcell hproj
    have hset : projectConfig g '' (liftFlow g s t '' (liftConfig g '' B))=F '' B := by
      rw [image_image,image_image]
      exact image_congr (fun Z _=>hcomp Z)
    rw [hset] at hm he
    exact ⟨hm,he.trans (hA'eq.trans hAeq)⟩
  have hIm : MeasurableSet I := (hImg D hDm Subset.rfl).1
  have hG (Y : Config g N) (hY : Y ∈ I) : G Y ∈ D ∧ F (G Y)=Y := by
    dsimp only [G,inverseLive]
    rw [dif_pos hY]
    exact Classical.choose_spec hY
  have hGoff (Y : Config g N) (hY : Y ∉ I) : G Y=Y := by
    dsimp only [G,inverseLive]
    rw [dif_neg hY]
  have hGF (Z : Config g N) (hZ : Z∈D) : G (F Z)=Z := by
    have hh := hG (F Z) (mem_image_of_mem F hZ)
    exact hinj hh.1 hZ hh.2
  have hGm : Measurable G := by
    intro B hB
    have he : G ⁻¹' B = F '' (B ∩ D) ∪ (B \ I) := by
      ext Y
      constructor
      · intro hY
        by_cases hi : Y∈I
        · exact Or.inl ⟨G Y,⟨hY,(hG Y hi).1⟩,(hG Y hi).2⟩
        · exact Or.inr ⟨(hGoff Y hi) ▸ hY,hi⟩
      · rintro (⟨Z,⟨hZ,hZD⟩,rfl⟩|⟨hY,hi⟩)
        · change G (F Z) ∈ B
          rwa [hGF Z hZD]
        · change G Y ∈ B
          rwa [hGoff Y hi]
    rw [he]
    exact (hImg (B ∩ D) (hB.inter hDm) inter_subset_right).1.union (hB.diff hIm)
  refine ⟨hIm,hinj,hGm,hGF,fun Y hY=>(hG Y hY).2,⟨hF,?_⟩⟩
  ext B hB
  rw [Measure.map_apply hF hB, Measure.restrict_apply (hF hB), Measure.restrict_apply hB]
  have he : F '' (F ⁻¹' B ∩ D)=B ∩ I := by
    ext Y
    constructor
    · rintro ⟨Z,⟨hZ,hZD⟩,rfl⟩
      exact ⟨hZ,mem_image_of_mem F hZD⟩
    · rintro ⟨hY,⟨Z,hZ,rfl⟩⟩
      exact ⟨Z,⟨hY,hZ⟩,rfl⟩
  have hh := (hImg (F ⁻¹' B ∩ D) ((hF hB).inter hDm) inter_subset_right).2
  rw [he] at hh
  exact hh.symm

end ThermalChaos.FlowProofs
