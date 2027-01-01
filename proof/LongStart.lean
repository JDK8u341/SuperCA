import Chunks
set_option autoImplicit false
open Region Space
namespace LongCase

def seed := cells (include_str "../examples/double-switch.txt")
def checkpoint0 := seed
def checkpoint1 := pairList (include_str "long/32256.xy")
def checkpoint2 := pairList (include_str "long/64512.xy")
def checkpoint3 := pairList (include_str "long/96768.xy")
def checkpoint4 := pairList (include_str "long/129024.xy")
end LongCase
