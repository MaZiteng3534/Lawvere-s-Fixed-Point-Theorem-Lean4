import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
namespace CategoryTheory
namespace Lawvere
open Limits
universe u v
variable {C : Type u} [Category.{v} C]
noncomputable section
variable [HasBinaryProducts C] [HasTerminal C]
variable {A Y P : C}

def diag (X : C) : X ⟶ X ⨯ X := prod.lift (𝟙 X) (𝟙 X)

def graph (ev : P ⨯ A ⟶ Y) (g : A ⟶ P) : A ⨯ A ⟶ Y :=
  prod.lift (prod.fst ≫ g) prod.snd ≫ ev

theorem lawvere_fixed_point (ev : P ⨯ A ⟶ Y) (g : A ⟶ P)
    (hg : ∀ f : A ⟶ Y, ∃ x : ⊤_ C ⟶ A,
      ∀ a : ⊤_ C ⟶ A, prod.lift (x ≫ g) a ≫ ev = a ≫ f)
    (t : Y ⟶ Y) : ∃ y : ⊤_ C ⟶ Y, y ≫ t = y := by
  obtain ⟨x, hx⟩ := hg (diag A ≫ graph ev g ≫ t)
  have hδ : x ≫ diag A = prod.lift x x := by
    apply prod.hom_ext <;> simp [diag]
  have hG : prod.lift x x ≫ prod.lift (prod.fst ≫ g) prod.snd = prod.lift (x ≫ g) x := by
    apply prod.hom_ext <;> simp
  refine ⟨prod.lift (x ≫ g) x ≫ ev, ?_⟩
  have hkey : (prod.lift (x ≫ g) x ≫ ev) ≫ t
      = x ≫ (diag A ≫ graph ev g ≫ t) := by
    calc (prod.lift (x ≫ g) x ≫ ev) ≫ t
        = prod.lift (x ≫ g) x ≫ (ev ≫ t) := Category.assoc _ _ _
      _ = (prod.lift x x ≫ prod.lift (prod.fst ≫ g) prod.snd) ≫ (ev ≫ t) := by rw [← hG]
      _ = ((x ≫ diag A) ≫ prod.lift (prod.fst ≫ g) prod.snd) ≫ (ev ≫ t) := by rw [← hδ]
      _ = x ≫ (diag A ≫ graph ev g ≫ t) := by
            simp only [Category.assoc, graph]
  exact hkey.trans (hx x).symm

theorem no_weaklyPointSurjective (ev : P ⨯ A ⟶ Y) (g : A ⟶ P)
    (hg : ∀ f : A ⟶ Y, ∃ x : ⊤_ C ⟶ A,
      ∀ a : ⊤_ C ⟶ A, prod.lift (x ≫ g) a ≫ ev = a ≫ f)
    (t : Y ⟶ Y) (ht : ∀ y : ⊤_ C ⟶ Y, y ≫ t ≠ y) : False := by
  obtain ⟨y, hy⟩ := lawvere_fixed_point ev g hg t
  exact ht y hy

end

end Lawvere

end CategoryTheory
