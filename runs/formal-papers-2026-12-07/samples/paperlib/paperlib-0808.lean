public section

universe v v' u u'

namespace CategoryTheory

section SzymczakCategory

variable {C : Type u} [Category.{v} C]

@[simp] lemma szymFunctor_obj (X : EndCat C) : (szymFunctor (C := C)).obj X = SzymCat.of X := rfl

end SzymczakCategory
end CategoryTheory
end
