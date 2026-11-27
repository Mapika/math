import Unsolved.Papers.HadamardMaskCheck

/-!
# The order-404 array from Turyn-type sequences of length 34

Jayathilake, Perera and Chamikara, Elixir Applied Mathematics 69 (2014),
23266–23272, print the four short input sequences on pp. 23270–23271.
Their base-sequence and T-sequence constructions give the four cyclic
words checked here over the integers.
https://www.elixirpublishers.com/articles/1679553477_201404072.pdf
-/

namespace HadamardMod128Order404
open HadamardModular
set_option maxRecDepth 10000

theorem integer_matrix : HasMH 0 404 := HadamardMaskCheck.of_masks (n:=101)
  0x19ce0b65564ec304bc04a90ea6 0x1f516263c64ec304bffb56f159 0x19ce0b6551b13cfb43fb56f159 0xae9d9c3e4ec304bffb56f159 (by decide +kernel)

theorem order404 : HasMH 128 404 := HadamardMaskCheck.of_masks (n:=101)
  0x19ce0b65564ec304bc04a90ea6 0x1f516263c64ec304bffb56f159 0x19ce0b6551b13cfb43fb56f159 0xae9d9c3e4ec304bffb56f159 (by decide +kernel)

#print axioms integer_matrix
#print axioms order404
end HadamardMod128Order404
