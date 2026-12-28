import RamseySeven.Comparison.Bernstein.Patch

/-! # Separate kernel checks for subtrees of a degree partition -/

noncomputable section
namespace RamseySeven.Bernstein

def Mesh.first : Mesh → Mesh
  | .cut m _ => m
  | m => m

def Mesh.second : Mesh → Mesh
  | .cut _ m => m
  | m => m

def Mesh.branch : Mesh → Bool
  | .cut _ _ => true
  | _ => false

theorem combine {side : Bool} {m : Mesh} {a : Patch} (h : m.branch = true)
    (l : fits side m.first (lower times a) = true)
    (r : fits side m.second (higher times a) = true) :
    fits side m a = true := by
  cases m with
  | final q => contradiction
  | cut b c => exact Bool.and_eq_true_iff.mpr ⟨l,r⟩

end RamseySeven.Bernstein
