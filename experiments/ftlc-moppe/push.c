#include <vulkan/vulkan_core.h>

// FTLC dispatches through numeric function IDs. Only the host compiler can
// call the native address the Vulkan loader returns for this extension.
void push_descriptors(PFN_vkCmdPushDescriptorSetKHR push,
                      VkCommandBuffer buffer, VkPipelineBindPoint point,
                      VkPipelineLayout layout, uint32_t set, uint32_t count,
                      const VkWriteDescriptorSet *writes) {
    push(buffer, point, layout, set, count, writes);
}
